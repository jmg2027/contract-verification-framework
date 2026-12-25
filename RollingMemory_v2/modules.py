"""검증 순서와 공개 정리 목록. 생성 코드와 검증기에서 같은 모듈 순서를 쓴다."""
from pathlib import Path
ROOT = Path(__file__).resolve().parent

GROUPS = {
 "v1": "SafeProgress PartialObservation Frontier Information RecoveryTradeoffs Synthesis BaseMemory CodeCapacity RetryModel RetryCapacity RobustCost FrontierBits Machines RobustEnvelope HistoryCompression FreshHints StreamCore Slice Amortize PotentialData Certificates Requests Winners LowerRates MemoryRule BlendMath RateMath JointFrontier StreamResults Interpretation",
 "T1": "T1Mealy T1Line T1Local T1Mean T1Stochastic T1Horizon T1Weight T1Limit T1Slice T1Controller T1Rate T1DScalar T1Dyadic T1Attain T1Coins T1Interval T1Mix",
 "T2": "T2Data T2Rates T2Minimal T2Share",
 "T3": "T3Trade T3Info T3Example",
 "T4": "T4Core T4Bounds T4API T4System T4Candidate T4Result T4Report",
 "NLC": "NLCKernel NLCStream NLCPolicy NLCProfiles NLCWorlds NLCRealizability NLCAtomic NLCHandoff NLCPrecision",
}
MODULES = {m:k for k,s in GROUPS.items() for m in s.split()}

def declarations(mods):
    for mod in mods:
        stack = []
        for line in (ROOT/(mod+".lean")).read_text(encoding='utf-8').splitlines():
            if line.startswith("namespace "):
                stack.append(line.split()[1])
            elif line.startswith("end "):
                if stack.pop() != line.split()[1]:
                    raise ValueError(mod)
            elif line.startswith("theorem "):
                yield MODULES[mod], mod, ".".join(stack + [line.split()[1]])
        if stack:
            raise ValueError(mod)
