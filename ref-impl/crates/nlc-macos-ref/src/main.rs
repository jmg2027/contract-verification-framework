//! CLI entrypoint for `nlc-macos-ref`:
//! - `--worker <db> <req_id> <effect_log> <scenario>` : child process invoked via `posix_spawn`
//! - `bench <dir> [samples]` : APFS empirical latency measurement (`c_cache`, `c_fsync`, `c_flock`, `c_spawn`)

use std::env;
use std::path::PathBuf;
use std::process::ExitCode;

use nlc_core::ReqId;
use nlc_macos_ref::{WorkerScenario, run_apfs_benchmark, run_worker_process};

fn main() -> ExitCode {
    let args: Vec<String> = env::args().collect();
    match args.get(1).map(String::as_str) {
        Some("--worker") => {
            let (
                Some(db),
                Some(req_raw),
                Some(lock_path),
                Some(tree_lock_path),
                Some(log),
                Some(scen_raw),
            ) = (
                args.get(2),
                args.get(3),
                args.get(4),
                args.get(5),
                args.get(6),
                args.get(7),
            )
            else {
                eprintln!(
                    "usage: nlc-macos-ref --worker <db> <req_id> <lock_path> <tree_lock_path> <effect_log> <scenario>"
                );
                return ExitCode::from(2);
            };
            let Ok(req_id) = ReqId::parse(req_raw) else {
                eprintln!("invalid req_id: {req_raw}");
                return ExitCode::from(2);
            };
            let Some(scenario) = WorkerScenario::parse_arg(scen_raw) else {
                eprintln!("invalid scenario: {scen_raw}");
                return ExitCode::from(2);
            };
            if let Err(err) = run_worker_process(
                &PathBuf::from(db),
                &req_id,
                &PathBuf::from(lock_path),
                &PathBuf::from(tree_lock_path),
                &PathBuf::from(log),
                scenario,
            ) {
                eprintln!("worker error: {err}");
                return ExitCode::from(1);
            }
            ExitCode::SUCCESS
        }
        Some("bench") => {
            let Some(dir) = args.get(2) else {
                eprintln!("usage: nlc-macos-ref bench <dir> [samples]");
                return ExitCode::from(2);
            };
            let samples: usize = args
                .get(3)
                .and_then(|s| s.parse::<usize>().ok())
                .unwrap_or(100);
            let Ok(exe) = env::current_exe() else {
                eprintln!("failed to resolve current_exe");
                return ExitCode::from(1);
            };
            match run_apfs_benchmark(&PathBuf::from(dir), &exe, samples) {
                Ok(res) => {
                    println!("sqlite_version={}", res.sqlite_version);
                    println!("sqlite_image={}", res.sqlite_image);
                    println!("samples={}", res.samples);
                    println!(
                        "c_cache_us: median={}, p95={}",
                        res.c_cache_median_us, res.c_cache_p95_us
                    );
                    println!(
                        "c_fsync_us: median={}, p95={}",
                        res.c_fsync_median_us, res.c_fsync_p95_us
                    );
                    println!("c_flock_us: median={}", res.c_flock_median_us);
                    println!("c_spawn_e2e_us: median={}", res.c_spawn_median_us);
                    println!("fsync_to_cache_ratio={:.2}x", res.fsync_to_cache_ratio);
                    ExitCode::SUCCESS
                }
                Err(err) => {
                    eprintln!("benchmark error: {err}");
                    ExitCode::from(1)
                }
            }
        }
        _ => {
            eprintln!(
                "usage:\n  nlc-macos-ref --worker <db> <req_id> <effect_log> <scenario>\n  nlc-macos-ref bench <dir> [samples]"
            );
            ExitCode::from(2)
        }
    }
}
