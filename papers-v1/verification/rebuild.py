from pathlib import Path
import sys,os,subprocess,hashlib,re
base=Path(__file__).resolve().parent
if not re.fullmatch('[a-zA-Z0-9_-]+',sys.argv[1]): raise ValueError('local directory only')
out=base/sys.argv[1]
out.mkdir()
lean=os.getenv('LEAN_EXE','lean')
env=dict(os.environ,LEAN_PATH=os.environ['ANT_LIB']+os.pathsep+str(out))
groups={'A': 'AntLS AntW AntStrip AntMin', 'B': 'Root Radius Joint', 'B/Actual': 'Actual', 'C': 'Basis Gradient Energy Blocks Window Cutoff Audit', 'C/Bridge': 'Match Rows Bound AuditBridge', 'D': 'Progression Positive Truncation', 'B/Rank': 'Rank', 'A/Torus': 'Cycle TorusEnergy TorusPeriodic TorusLaw TorusBound', 'A/Harris': 'Harris HarrisEvents HarrisGrid HarrisRect HarrisChain HarrisPlane HarrisRadius', 'C/Circuit': 'Split Condition Link AuditCircuit Rectangles AuditRect', 'B/Pole': 'Pole PoleLink', 'D/Series/RC': 'DomainProgression SectionSeries', 'D/Minimal': 'Minimal', 'D/Connect': 'Connect', 'B/Exact': 'Exact Horizontal', 'A/Explore': 'ExploreStep ExploreTransfer ExplorePath ExploreTail ExploreScale ExploreRadial', 'A/Full': 'FullCritical FullIndep FullBand FullCut FullArm FullBoxes', 'B/Moving': 'Moving Bridge Sharp', 'A/Cross': 'CrossPaths CrossLimit CrossActual', 'B/Flow': 'Flux Total Counts FlowEnergy', 'B/Pair': 'Pair Optima', 'D/Jets/RC': 'JetFormula Tri Jets Mixed Extra', 'A/Centroid': 'TrialCut TrialLocal TrialBary TrialLaw TrialMoment TrialResidual TrialCentroid TrialActual TrialTests', 'B/FlowMin': 'Reach Curl Construct Finite', 'D/RankBridge/RC': 'Fiber RankPole FullRank', 'B/Potential': 'Rooted Coeff Low Rational PotMin FlowRat JointMin', 'D/Deficient/RC': 'Samples Rays Tags Defect Guarantee', 'A/Abe': 'AbeEdge AbeLaw AbeRoute AbeLimit AbeTail AbeRSW AbeCount AbeCover AbePC AbeActual AbeMeas AbeTests', 'D/Modulus': 'Modulus Criterion', 'D/Laurent/RC': 'Embedding Laurent', 'A/Axial': 'AxialSides AxialCell AxialBK AxialPath AxialLaw AxialArm AxialBlock AxialRate AxialFinite AxialUniform AxialCont AxialLimit', 'B/Cut': 'Trunc Top CutBound Schur Walk Average Repair Edge JointRepair Invert Boundary Grow Candidates Weight Expand PathBound Grouped FinalBound', 'D/Laurent/Finite/RC': 'Safe Bounded MixedFinite Shift FiniteRank PolyFinite', 'B/Upper': 'Moment Tail ExactRoot', 'D/Laurent/Inverse/RC': 'Recip PoleField Concrete Inclusion', 'A/Window': 'WindowRadial WindowCenter WindowEnergy WindowFirst WindowWeight WindowMarked WindowUpper WindowLS WindowMinimum', 'C/Volume': 'VolCentroid', 'B/AbeJoin': 'AbeJoin', 'B/ExactIff': 'CompareW ExactIff', 'C/Three': 'ThreeLaw ThreeRun ThreePath ThreeAxis ThreeSmall ThreeFive', 'D/Differential/RC': 'SeriesDiff ExtendDiff ClosedDiff JetsLaurent', 'A/Segment': 'SegmentForce SegmentMean SegmentLower SegmentSparse', 'B/FlowRoot': 'LowerFlow', 'C/Walk': 'WalkStep WalkMax WalkRate WalkZero WalkTest', 'D/CompJoint': 'CPExpand CPEliminate CPCompare CPTransfer CPComposite', 'D/Progression/RC': 'PPTailAP PPBoxes PPAllOrders PPRankOrders PPTransport PPUniversal', 'A/Couple': 'CoupleCancel CoupleDelta CoupleWrap CoupleBill CoupleWalk CoupleWind CoupleArm CoupleFinal', 'C/Pressure': 'PressBase PressMeet PressHalf PressMax', 'D/Sparse/RC': 'SPPositive ProjectRat SparseField SparseOrders', 'D/Relative/RC': 'RelRing RelBridge RelMixed RelField RelSparse RelOrders RelClosed', 'A/Slopes': 'SlopeRight SlopeFour SlopeFinal', 'B/FaceJoint': 'Faces Avg RepairFlow FixedFlow FaceWalk ColumnsF FaceBlocks Mass Operator FiniteFlow FlowLimit ClosedInput', 'C/LogLower': 'LogLower', 'A/Square': 'SquareWalk SquareWind SquareAvg SquareTower SquareCombo SquareEdge SquareGroup SquareFinal', 'SharpLower': 'SharpLower', 'B/FaceLaw': 'FaceGram FaceBessel FaceShift FaceEndpoint FaceProjection', 'D/Moving/RC': 'Ratios NoBlocks ClearMany Obstruction Force MovingField GermRatio GermTest MovingOrders', 'B/ClusterFace': 'ClosedLink ClusterPsi ClusterTail MajorFace ErrorFace FaceVolume', 'C/LogUpper': 'PressWeight TailWeight TransportUpper GridTail DiamArm ArmBudget Upper12 CriticalRate Endpoints12 Closed12'}
def run(*args):
    print(args,flush=True)
    subprocess.run([lean,*args],cwd=out,env=env,timeout=150,check=True)
run('--version')
import json
arts={}
def setup(m):
    (out/'setup.json').write_text(json.dumps(dict(name=m,isModule=False,dynlibs=[],plugins=[],options={},importArts=arts)))
if os.getenv('LOCAL_EXTRA'):
    for line in (base/'extra.txt').read_text().splitlines():
        sha,m=line.split()
        src=Path(os.environ['LOCAL_EXTRA']).joinpath(*m.split('.')).with_suffix('.lean')
        assert hashlib.sha256(src.read_bytes()).hexdigest()==sha
        setup(m)
        run('-j1','--setup=setup.json','--root='+os.environ['LOCAL_EXTRA'],'-o',m+'.olean',str(src))
        arts[m]=[str(out/(m+'.olean'))]

groups['Review']='P2BellRank OpenStep LayerOpen RootOpen RestoreOpen TransportBound OpenSchedule P2Polygon TerminalZeta TerminalEval TerminalCluster TerminalMask TerminalEdge TerminalJoint TerminalLow'
names=[]
for folder,modules in groups.items():
    for m in modules.split():
        f=m+'.lean'
        data=(base/folder/f).read_bytes()
        (out/f).write_bytes(data)
        print(hashlib.sha256(data).hexdigest(),f,flush=True)
        names.append(m)
audit=''.join('import '+m+'\n' for m in names)
for t in 'AntPole.Progressions.T1 AntPole.Progressions.robust AntPole.Progressions.iff_rank AntPole.Progressions.must Fuse.polynomial Fuse.H_log Press.pos Press.right Press.pc_half Press.interior Press.near_one AntPole.Sparse.T2 AntPole.Relative.T1 AntPole.Relative.T2 AntPole.Relative.fieldClosed Slopes.H_log Slopes.polynomial AntMean.finiteBound AntFlowRoot.limit AntFlowRoot.closedLimit Press.log22 Press.log25 SqPath.polynomial SqPath.H_log Press.log14 AntFace.toClosed AntFace.projectedLimit AntPole.Moving.T5 AntPole.Moving.criterion AntClosed.volumeLimit Press.closed12 Press.grid_tail Axis.two_sided Axis.H_sparse AntFlowRoot.lower AntPole.Comp.independentAP AntPole.Comp.independentRank Three.exact_five Three.explicit_lb Three.strict Walk.real_limit Walk.nonvacuous Walk.at_zero Walk.upper AntUpper.limitRoot AntUpper.upperRoot AntPole.Bounded.fieldAP AntPole.Bounded.fieldRank Axis.rate_limit Axis.radial_estimate Axis.H_upper Axis.least_upper AntUpper.feasible_limit_iff AntUpper.crossing_of_abe AntUpper.limit_of_abe AntPole.Differential.fieldClosed AntPole.Differential.independentAP AntPole.Differential.independentRank AntVolume.pc_centroid AntCut.jointBound Axis.finite_arm Axis.uniform Axis.cont AntPole.Bounded.onPoly AntPole.Bounded.rankPoly AntPole.Laurent.independent AntPole.Laurent.byRank Axis.blockT AntCut.jointRepair AntCut.actualSchur AntAbe.actual_W AntPole.Modulus.actual AntPole.Modulus.criterion_least AntMin.joint AntPole.Counter.criterion AntAbe.many_of_abe AntAbe.size_of_volume AntAbe.lower AntAbe.upper AntGlue.actual_from_decay AntConstruct.exists_iff AntConstruct.paired AntPole.Fourier.rank_field AntPair.optima AntPair.product AntPair.pairing AntPole.Mixed.independent_field AntFlow.lower AntFlow.necessary AntGlue.actual_from_packing AntGlue.actual_from_boxes AntExact.lower AntExact.exactLower AntPole.Connect.independent_series AntPole.Connect.independent AntCycle.from_critical AntExact.necessary AntMoving.obstruction AntMoving.seriesCancel AntGlue.from_rectangles AntCycle.radius_energy AntGlue.from_paths AntPole.poleRank SectionSeries.section_witness Minimal.choose AntCycle.P1 AntCycle.many_events ResidueRank.rankTest ResidueRank.deficient ResidueRank.fresh AntBridge.matrix_bound AntW.attained AntW.spatial AntW.combinatorial AntRoot.S454 ActualP1.actual AntBridge.total_energy Site.p1_energy Truncation.isolate PositiveBases.sparse_obstruction Progression.root_obstruction Tail.contract AntPole.Progressions.T4Bell AntPole.Progressions.T4Single OpenStep.pressure_step OpenStep.scheduled LastStep.terminal_low LastStep.bound AntPole.Polygon.independent'.split():
    audit+='#check '+t+'\n#print axioms '+t+'\n'
(out/'Combined.lean').write_text(audit)

from concurrent.futures import ThreadPoolExecutor,wait,FIRST_COMPLETED
workers=int(os.getenv('ANT_JOBS','2'))
if not 1<=workers<=6: raise ValueError(workers)
def build(m):
    wd=out/m
    wd.mkdir()
    (wd/'setup.json').write_text(json.dumps(dict(name=m,isModule=False,dynlibs=[],plugins=[],options={},importArts=arts)))
    args=('-j1','--setup='+m+'/setup.json','-o',m+'.olean',m+'.lean')
    p=subprocess.run([lean,*args],cwd=out,env=env,timeout=240,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    print(str(args)+'\n'+p.stdout,end='',flush=True)
    p.check_returncode()
deps={m:set(re.findall(r'(?m)^\s*import\s+(\w+)',(out/(m+'.lean')).read_text(encoding='utf-8-sig')))&set(names) for m in names}
deps['Combined']=set(names)
pending=list(deps)
done=set()
active={}
with ThreadPoolExecutor(max_workers=workers) as pool:
    while pending or active:
        for m in pending[:]:
            if len(active)>=workers: break
            if deps[m]<=done:
                pending.remove(m)
                active[pool.submit(build,m)]=m
        if not active: raise ValueError(pending)
        for task in wait(active,return_when=FIRST_COMPLETED).done:
            task.result()
            done.add(active.pop(task))
print('PASS')
