import ConLecheX86.F2.Prove.F7.UnfoldDefBase
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.M3a.RedLink
import ConLecheX86.M1.LinkBase
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F5c.ConstAtC
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KEnv
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KSpine
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F7.UnfoldDefC
import ConLecheX86.F2.Prove.F7.Whnf
import ConLecheX86.F2.Prove.F7.WhnfModel
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.F7.WhnfCoreCode
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Prove.F7.UnfoldCode2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.Hand.Prove.F7.U79.Tail
import ConLecheX86.F2.Prove.F7.UnfoldDefM
import ConLecheX86.Prove.F5.Spine
import X86WP.Loop.Tactic
import ConLecheX86.F2.Prove.UwL.Base
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Store.GenView2
import ConLecheX86.Prove.F7.WcR5Aux
import ConLecheX86.F2.Prove.F5.Spine2
import ConLecheX86.F2.Prove.Env.FindLemmas
import ConLecheX86.Hand.Prove.Env.FindInline
import ConLecheX86.F2.Store.GivenUnits
import ConLecheX86.F2.Store.GivenWords

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvAcc CRecAt CRecOK KindAt kindOf ckOf u32At ListAt
  listWords)

namespace ConLecheX86.F2.Prove.F7.UnfoldDef
open_if_ns ConLecheX86.Prove

variable [XHost] (W : KView)

theorem codeUD_eq79 : ConLecheX86.F2.Prove.F7.UnfoldCode.codeUD = ConLecheX86.Hand.Prove.F7.U79.UnfoldD.code := rfl

/-- The block `unfold_def__cv_k` (where the cache hit and the return of `const_val_at` meet) sits right after the
found case's block `unfold_def__ef_k`. -/
theorem cvk_infix {k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F7.U79.UnfoldD.code k) :
    XInfixAt ConLecheX86.Hand.Prove.F7.U79.UnfoldD.d2c (k + ConLecheX86.Hand.Prove.F7.U79.UnfoldD.d0.length + ConLecheX86.Hand.Prove.F7.U79.UnfoldD.d1.length + ConLecheX86.Hand.Prove.F7.U79.UnfoldD.d2.length + ConLecheX86.Hand.Prove.F7.U79.UnfoldD.d2k.length) :=
  X86WP.infix_append_left (X86WP.infix_append_right (X86WP.infix_append_right (X86WP.infix_append_right
    (X86WP.infix_append_right
      (show XInfixAt (ConLecheX86.Hand.Prove.F7.U79.UnfoldD.d0 ++ ConLecheX86.Hand.Prove.F7.U79.UnfoldD.d1 ++ ConLecheX86.Hand.Prove.F7.U79.UnfoldD.d2 ++ ConLecheX86.Hand.Prove.F7.U79.UnfoldD.d2k ++ ConLecheX86.Hand.Prove.F7.U79.UnfoldD.d2c ++ ConLecheX86.Hand.Prove.F7.U79.UnfoldD.d3 ++ ConLecheX86.Hand.Prove.F7.U79.UnfoldD.d4 ++ ConLecheX86.Hand.Prove.F7.U79.UnfoldD.d5 ++ ConLecheX86.Hand.Prove.F7.U79.UnfoldD.d6 ++
        ConLecheX86.Hand.Prove.F7.U79.UnfoldD.d7 ++ ConLecheX86.Hand.Prove.F7.U79.UnfoldD.d8 ++ ConLecheX86.Hand.Prove.F7.U79.UnfoldD.d9) k from hk)))))

/-! ## The cut table: the entry, the walk's loop head, the walk's end, the found case of `env_find`'s path -/

/-- The cuts; `s0` is the state at the entry (its frame values are the pushed words). -/
inductive Cut5 | entry | loop (s0 : MachineData) (cur n : Nat) | done (s0 : MachineData) (kk hd : Nat)
  | efk (s0 : MachineData) (kk hd nm lsu : Nat) (c : CInfoH) (φc : Nat)

/-- What holds at the entry. -/
def EntryPre (nu : Nat) (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) Handle) (t s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧
    Kept t s ∧ s.regs.rsp.toBitVec.toNat % 16 = 8 ∧
    (ConLecheX86.F2.Prove.F7.Whnf.udC (ConLecheX86.F2.Prove.F7.KView.withEnv W) nu).args x s ∧
    (ConLecheX86.F2.Prove.F7.Whnf.udC (ConLecheX86.F2.Prove.F7.KView.withEnv W) nu).acc x s

/-- The registers of the body after the frame of the entry state `s0` is pushed: `rbx = e`, `r14`, `r15` the
store's bases. -/
def BodyRegs (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) Handle) (t s0 s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = s0.regs.rsp.toBitVec - 40#64 ∧ s.regs.rbx.toBitVec.toNat = x.a ∧
    s.regs.r14.toBitVec = x.S ∧ s.regs.r15.toBitVec = x.B ∧ s.df = false ∧ Kept t s

def cuts5 (nu : Nat) (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) Handle) (R : SepProp) (ra : Int64)
    (t : MachineData) : Cuts Cut5 where
  lab
    | .entry => "unfold_def"
    | .loop _ _ _ => "unfold_def__sl_loop"
    | .done _ _ _ => "unfold_def__sl_done"
    | .efk .. => "unfold_def__ef_k"
  pre
    | .entry => fun s => EntryPre W nu x t s
    | .loop s0 cur n => fun s => EntryPre W nu x t s0 ∧ BodyRegs W x t s0 s ∧
        s.regs.rdx.toBitVec.toNat = cur ∧ s.regs.r12.toBitVec = 0#64 - BitVec.ofNat 64 n ∧
        Red.numArgsS x.σ.store x.a 0 = Red.numArgsS x.σ.store cur n ∧
        Red.appFnS x.σ.store x.a = Red.appFnS x.σ.store cur ∧
        (∃ f a, x.σ.store.viewE? cur = some (.app f a)) ∧ n + cur ≤ x.a
    | .done s0 kk hd => fun s => EntryPre W nu x t s0 ∧ BodyRegs W x t s0 s ∧
        s.regs.rdx.toBitVec.toNat = hd ∧ s.regs.r12.toBitVec = 0#64 - BitVec.ofNat 64 kk ∧
        Red.numArgsS x.σ.store x.a 0 = some kk ∧ Red.appFnS x.σ.store x.a = some hd ∧
        (x.σ.store.viewE? hd).isSome
    | .efk s0 kk hd nm lsu c φc => fun s => EntryPre W nu x t s0 ∧ BodyRegs W x t s0 s ∧
        s.regs.rbp.toBitVec.toNat = hd ∧ s.regs.r12.toBitVec = 0#64 - BitVec.ofNat 64 kk ∧
        Red.numArgsS x.σ.store x.a 0 = some kk ∧ Red.appFnS x.σ.store x.a = some hd ∧
        x.σ.store.viewE? hd = some (.const nm lsu) ∧ x.fe.findV x.σ.store nm = some c ∧
        CRecAt x.x.env c s.regs.rax.toBitVec s.regs.rdx.toBitVec ∧ φc ≤ x.φ
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
          ((KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B x.x ∗
            KnotWords x.S x.lim x.φ x.e ∗ emp ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R))
    | .loop s0 _ _ => fun _ => SepProp.Satisfies (KAt (ConLecheX86.F2.Prove.F7.KView.withEnv W) x x.x x.φ emp
        (s0.regs.rsp.toBitVec - 40#64)
        (Fr s0.regs.rsp.toBitVec ra.toBitVec s0.regs.r13.toBitVec s0.regs.r12.toBitVec s0.regs.rbp.toBitVec
          s0.regs.rbx.toBitVec R))
    | .done s0 _ _ => fun _ => SepProp.Satisfies (KAt (ConLecheX86.F2.Prove.F7.KView.withEnv W) x x.x x.φ emp
        (s0.regs.rsp.toBitVec - 40#64)
        (Fr s0.regs.rsp.toBitVec ra.toBitVec s0.regs.r13.toBitVec s0.regs.r12.toBitVec s0.regs.rbp.toBitVec
          s0.regs.rbx.toBitVec R))
    | .efk s0 _ _ _ _ _ φc => fun _ => SepProp.Satisfies (KAt (ConLecheX86.F2.Prove.F7.KView.withEnv W) x x.x φc emp
        (s0.regs.rsp.toBitVec - 40#64)
        (Fr s0.regs.rsp.toBitVec ra.toBitVec s0.regs.r13.toBitVec s0.regs.r12.toBitVec s0.regs.rbp.toBitVec
          s0.regs.rbx.toBitVec R))
  meas
    | .entry => fun _ => x.a + 3
    | .loop _ cur _ => fun _ => cur + 2
    | .done _ _ _ => fun _ => 1
    | .efk .. => fun _ => 0

theorem neg_add (n m : Nat) :
    0#64 - BitVec.ofNat 64 n - BitVec.ofNat 64 m = 0#64 - BitVec.ofNat 64 (n + m) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  lia

/-! ## The entry: the frame, the first tag test -/

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F7.U79.UnfoldD.code k) (nu : Nat) (hnu : 128 ≤ nu)
    (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) Handle) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts5 W nu x R ra t).Region ((ConLecheX86.F2.Prove.F7.Whnf.udC (ConLecheX86.F2.Prove.F7.KView.withEnv W) nu).Outcome 0 x R ra t) .entry := by
  xenter hk
  have hpre0 := hpre
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨h14, h15, ⟨hdi, hlive⟩, hrep, hφn, hφt, hlo, hneed⟩,
    ⟨hacc, -, harea⟩⟩ := hpre
  have hacc0 := hacc
  obtain ⟨hsA, htA, heA, hhA, hkA⟩ := hacc
  have hneed' : x.lo.toNat + nu ≤ s.regs.rsp.toBitVec.toNat := hneed
  have h40 : x.lo.toNat + 40 ≤ s.regs.rsp.toBitVec.toNat := by lia
  have hok := hrep.1
  have hB : RdOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := by
    rw [h15]; exact hsA.2.1
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hlive
  obtain ⟨htag, -, -, h2, h32⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hok hv
  have hdx : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat = x.a := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hdi]; lia
  simp only [KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
  rw [← h14, ← h15, ← hsp]
  rw [frame_split40 h40]
  have hfr : StackAt 40 s.regs.rsp.toBitVec := harea.guard h40
  obtain ⟨hfrR, hfrW⟩ := hfr
  xstep 9
  xnorm
  refine ConLecheX86.F2.Store.Given.wpS_units (B := s.regs.r15.toBitVec) (us := x.x.img.us) (by xent) hB (fun hU => ?_)
  obtain ⟨rd0, ra0⟩ := hU.tag (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)) (by lia)
  xrun hk
  ·
    have hb : (BitVec.setWidth 8
        (x.x.img.us.getD (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat 0#32) == 5#8) =
        false := by assumption
    rw [hdx] at hb
    have hna := ConLecheX86.F2.Prove.F5.Spine.not_app_of_tag htag hb
    xcut (.done s 0 x.a)
    · exact ⟨hpre0, ⟨by first | rfl | ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), hdx, h14, h15, hdf, Kept.intro⟩, hdx, by simp,
        ConLecheX86.F2.Prove.F5.Spine.numArgsS_other hv hna 0,
        ConLecheX86.F2.Prove.F5.Spine.appFnS_other hv hna, hlive⟩
    · simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2, Fr]
      rw [← h14, ← h15]
      xsep hm
    · lia
  ·
    have hb : BitVec.setWidth 8
        (x.x.img.us.getD (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat 0#32) = 5#8 := by
      assumption
    rw [hdx] at hb
    obtain ⟨f, a, rfl⟩ := ConLecheX86.F2.Prove.F5.Spine.app_of_tag htag hb
    xcut (.loop s x.a 0)
    · exact ⟨hpre0, ⟨by first | rfl | ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), hdx, h14, h15, hdf, Kept.intro⟩, hdx, by simp, rfl, rfl, ⟨f, a, hv⟩, by lia⟩
    · simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2, Fr]
      rw [← h14, ← h15]
      xsep hm
    · lia

/-! ## The walk's loop (the region of `spine_len`'s loop cut, the count negated in `r12`) -/

set_option maxHeartbeats 4000000 in
theorem r_loop {k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F7.U79.UnfoldD.code k) (nu : Nat)
    (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) Handle) (R : SepProp) (ra : Int64) (t : MachineData)
    (s0 : MachineData) (cur n : Nat) :
    (cuts5 W nu x R ra t).Region ((ConLecheX86.F2.Prove.F7.Whnf.udC (ConLecheX86.F2.Prove.F7.KView.withEnv W) nu).Outcome 0 x R ra t)
      (.loop s0 cur n) := by
  xenter hk
  obtain ⟨hpre0, hbody, hdx, hr12, hnum, hfn, ⟨f, a, hv⟩, hbd⟩ := hpre
  have hpre0' := hpre0
  obtain ⟨-, -, -, -, -, ⟨-, -, -, hrep, -⟩, ⟨⟨hsA, -⟩, -, -⟩⟩ := hpre0'
  obtain ⟨hrsp, hrbx, h14, h15, hdf, -⟩ := hbody
  have hok := hrep.1
  have hB : RdOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := by
    rw [h15]; exact hsA.2.1
  obtain ⟨-, ⟨hu1, hu2⟩, h1, h2, h32⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hok hv
  obtain ⟨hf, ha, hlf, -⟩ := ConLecheX86.F2.Prove.F5.Spine.app_kids hok.wf hv
  obtain ⟨vf, hvf⟩ := Option.isSome_iff_exists.mp hlf
  obtain ⟨htagf, hflf, hf1, hf2, hf32⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hok hvf
  have hdx' : s.regs.rdx.toBitVec.toNat + 1 < x.x.img.us.length := by lia
  have hu1' : x.x.img.us.getD (cur + 1) 0#32 = BitVec.ofNat 32 f := hu1
  simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2, Fr]
  rw [← h14, ← h15]
  have hfv : (BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rdx.toBitVec.toNat + 1) 0#32)).toNat = f := by
    rw [hdx, hu1']; exact ConLecheX86.F2.Prove.F5.Spine.unit_zext (by lia)
  have hb1 : (BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rdx.toBitVec.toNat + 1) 0#32)).toNat + 1 <
      x.x.img.us.length := by lia
  xnorm
  refine ConLecheX86.F2.Store.Given.wpS_units (B := s.regs.r15.toBitVec) (us := x.x.img.us) (by xent) hB (fun hU => ?_)
  obtain ⟨rd0, ra0⟩ := hU.unit s.regs.rdx.toBitVec 4 1 rfl hdx'
  obtain ⟨rd1, ra1⟩ := hU.tag (BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rdx.toBitVec.toNat + 1) 0#32)) (by lia)
  xstep 5
  rotate_left 1
  ·
    have hb : BitVec.setWidth 8 (x.x.img.us.getD
        (BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rdx.toBitVec.toNat + 1) 0#32)).toNat 0#32) = 5#8 := by
      assumption
    rw [hfv] at hb
    obtain ⟨f', a', rfl⟩ := ConLecheX86.F2.Prove.F5.Spine.app_of_tag htagf hb
    obtain ⟨hw1, -⟩ := hflf
    have hw1' : x.x.img.us.getD (f + 1) 0#32 = BitVec.ofNat 32 f' := hw1
    obtain ⟨hf', -, hlf', -⟩ := ConLecheX86.F2.Prove.F5.Spine.app_kids hok.wf hvf
    obtain ⟨vf', hvf'⟩ := Option.isSome_iff_exists.mp hlf'
    obtain ⟨htagf', -, -, hf'2, hf'32⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hok hvf'
    have hf'v : (BitVec.setWidth 64 (x.x.img.us.getD
        ((BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rdx.toBitVec.toNat + 1) 0#32)).toNat + 1) 0#32)).toNat = f' := by
      rw [hfv, hw1']; exact ConLecheX86.F2.Prove.F5.Spine.unit_zext (by lia)
    have hb2 : (BitVec.setWidth 64 (x.x.img.us.getD
        ((BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rdx.toBitVec.toNat + 1) 0#32)).toNat + 1) 0#32)).toNat <
        x.x.img.us.length := by lia
    obtain ⟨rd2, ra2⟩ := hU.unit (BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rdx.toBitVec.toNat + 1) 0#32)) 4 1 rfl hb1
    obtain ⟨rd3, ra3⟩ := hU.tag (BitVec.setWidth 64 (x.x.img.us.getD ((BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rdx.toBitVec.toNat + 1) 0#32)).toNat + 1) 0#32)) hb2
    xrun hk
    ·
      have hb' : BitVec.setWidth 8 (x.x.img.us.getD (BitVec.setWidth 64 (x.x.img.us.getD
          ((BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rdx.toBitVec.toNat + 1) 0#32)).toNat + 1)
            0#32)).toNat 0#32) = 5#8 := by
        assumption
      rw [hf'v] at hb'
      obtain ⟨f'', a'', rfl⟩ := ConLecheX86.F2.Prove.F5.Spine.app_of_tag htagf' hb'
      xcut (.loop s0 f' (n + 1 + 1))
      · refine ⟨hpre0, ⟨hrsp, hrbx, h14, h15, hdf, Kept.intro⟩, hf'v, ?_, ?_, ?_, ⟨f'', a'', hvf'⟩, by lia⟩
        · rw [hr12, neg_add]
        · rw [hnum, ConLecheX86.F2.Prove.F5.Spine.numArgsS_app hv hf,
            ConLecheX86.F2.Prove.F5.Spine.numArgsS_app hvf hf']
        · rw [hfn, ConLecheX86.F2.Prove.F5.Spine.appFnS_app hv hf, ConLecheX86.F2.Prove.F5.Spine.appFnS_app hvf hf']
      · simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2, Fr]
        rw [← h14, ← h15]
        xsep hm
      all_goals (first | lia | (show f' + 2 < cur + 2; lia))
    ·
      have hb' : (BitVec.setWidth 8 (x.x.img.us.getD (BitVec.setWidth 64 (x.x.img.us.getD
          ((BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rdx.toBitVec.toNat + 1) 0#32)).toNat + 1)
            0#32)).toNat 0#32) == 5#8) = false := by
        assumption
      rw [hf'v] at hb'
      have hna := ConLecheX86.F2.Prove.F5.Spine.not_app_of_tag htagf' hb'
      xcut (.done s0 (n + 1 + 1) f')
      · refine ⟨hpre0, ⟨hrsp, hrbx, h14, h15, hdf, Kept.intro⟩, hf'v, ?_, ?_, ?_, hlf'⟩
        · rw [hr12, neg_add]
        · rw [hnum, ConLecheX86.F2.Prove.F5.Spine.numArgsS_app hv hf,
            ConLecheX86.F2.Prove.F5.Spine.numArgsS_app hvf hf', ConLecheX86.F2.Prove.F5.Spine.numArgsS_other hvf' hna]
        · rw [hfn, ConLecheX86.F2.Prove.F5.Spine.appFnS_app hv hf, ConLecheX86.F2.Prove.F5.Spine.appFnS_app hvf hf',
            ConLecheX86.F2.Prove.F5.Spine.appFnS_other hvf' hna]
      · simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2, Fr]
        rw [← h14, ← h15]
        xsep hm
      all_goals (first | lia | (show 1 < cur + 2; lia))
  ·
    xrun hk
    have hb : (BitVec.setWidth 8 (x.x.img.us.getD
        (BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rdx.toBitVec.toNat + 1) 0#32)).toNat 0#32) == 5#8) =
        false := by
      assumption
    rw [hfv] at hb
    have hna := ConLecheX86.F2.Prove.F5.Spine.not_app_of_tag htagf hb
    xcut (.done s0 (n + 1) f)
    · refine ⟨hpre0, ⟨hrsp, hrbx, h14, h15, hdf, Kept.intro⟩, hfv, ?_, ?_, ?_, hlf⟩
      · rw [hr12, neg_add]
      · rw [hnum, ConLecheX86.F2.Prove.F5.Spine.numArgsS_app hv hf, ConLecheX86.F2.Prove.F5.Spine.numArgsS_other hvf hna]
      · rw [hfn, ConLecheX86.F2.Prove.F5.Spine.appFnS_app hv hf, ConLecheX86.F2.Prove.F5.Spine.appFnS_other hvf hna]
    · simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2, Fr]
      rw [← h14, ← h15]
      xsep hm
    all_goals (first | lia | (show 1 < cur + 2; lia))

/-! ## The walk's end: the head's tests, `env_find`, `const_val_at`, then `tail79` -/

set_option maxHeartbeats 40000000 in
theorem r_done {k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F7.U79.UnfoldD.code k) (nd nu : Nat)
    (hnd : nd ≤ 65536) (hnu : 128 ≤ nu)
    (hEF : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hCV : (ConLecheX86.F2.Prove.F5c.constValAtK (ConLecheX86.F2.Prove.F7.KView.withEnv W)).Meets 0
      (Kraken.Labels.label! "const_val_at"))
    (hV : TablesKeep2 (ConLecheX86.F2.Prove.F7.KView.withEnv W).T)
    (hmk : ConLecheX86.F2.Prove.Store.MkApp.mkAppC2.Meets nd (Kraken.Labels.label! "st_mk_app"))
    (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) Handle) (R : SepProp) (ra : Int64) (t : MachineData)
    (s0 : MachineData) (kk hd : Nat) :
    (cuts5 W nu x R ra t).Region ((ConLecheX86.F2.Prove.F7.Whnf.udC (ConLecheX86.F2.Prove.F7.KView.withEnv W) nu).Outcome 0 x R ra t)
      (.done s0 kk hd) := by
  xenter hk
  have hpre0 := hpre.1
  obtain ⟨⟨hsp, hsaved, hdf0, hkept, hal, ⟨h14e, h15e, ⟨hdi, hlive⟩, hrep, hφn, hφt, hlo, hneed⟩,
    ⟨hacc, -, harea⟩⟩, ⟨hrsp, hrbx, h14, h15, hdfc, -⟩, hrdx', hr12, hnum, hfn, hviewhd⟩ := hpre
  obtain ⟨⟨rax, rbx, rcx, rdx, rsi, rdi, ⟨rspb⟩, rbp, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    zmms, status, df, dmem⟩ := s
  simp only at hrsp hrbx h14 h15 hdfc hrdx' hr12
  have e14 : r14 = s0.regs.r14 := UInt64.toBitVec_inj.mp (h14.trans h14e.symm)
  have e15 : r15 = s0.regs.r15 := UInt64.toBitVec_inj.mp (h15.trans h15e.symm)
  subst hrsp hdfc e14 e15
  have hacc0 := hacc
  obtain ⟨hsA, htA, heA, hhA, hkA⟩ := hacc
  have hS := hsA.state
  rw [← h14] at hS
  have hneed' : x.lo.toNat + nu ≤ s0.regs.rsp.toBitVec.toNat := hneed
  have h40 : x.lo.toNat + 40 ≤ s0.regs.rsp.toBitVec.toNat := by lia
  have h48 : x.lo.toNat + 48 ≤ s0.regs.rsp.toBitVec.toNat := by lia
  have hfr : StackAt 40 s0.regs.rsp.toBitVec := harea.guard h40
  obtain ⟨hfrR, hfrW⟩ := hfr
  have hareaC : StackArea x.lo (s0.regs.rsp.toBitVec - 40#64 - 8#64) := by
    rw [sub40_8 _ (by lia)]; exact harea.below (by lia)
  have hlo8C : x.lo.toNat + 8 ≤ (s0.regs.rsp.toBitVec - 40#64).toNat := by
    rw [sub40_nat _ (by lia)]; lia
  have halC : (s0.regs.rsp.toBitVec - 40#64).toNat % 16 = 0 := sub40_al _ (by lia) hal
  have hok := hrep.1
  obtain ⟨vhd, hvhd⟩ := Option.isSome_iff_exists.mp hviewhd
  obtain ⟨htag, hfl, h2h, hend, hw32⟩ := live_facts2 hok hvhd
  have hup := Node.units_pos (Node.e vhd)
  have hB : RdOK s0.regs.r15.toBitVec (4 * x.x.img.us.length) := by
    rw [h15]; exact hsA.2.1
  have hkk : kk ≤ x.a := numArgs_le x.a hnum
  have hdi' : rdx.toBitVec.toNat < x.x.img.us.length := by lia
  have hWr : WrOK s0.regs.r14.toBitVec 4096 := hS
  simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2, Fr]
  rw [← h14, ← h15]
  xnorm
  refine ConLecheX86.F2.Store.Given.wpS_units (B := s0.regs.r15.toBitVec) (us := x.x.img.us) (by xent) hB (fun hU => ?_)
  obtain ⟨rd0, ra0⟩ := hU.tag rdx.toBitVec hdi'
  xstep 4
  rotate_left 1
  ·
    have ht4 : BitVec.setWidth 8 (x.x.img.us.getD rdx.toBitVec.toNat 0#32) = 4#8 := by assumption
    have hte : tagOf (Node.e vhd) = 4 := by
      have h4 := tag32u x.x.img.us rdx.toBitVec.toNat
      rw [hrdx', htag] at h4
      rw [hrdx'] at ht4
      rw [← h4, ht4]; rfl
    obtain ⟨nm, lsu, rfl⟩ := ConLecheX86.Prove.F7.WhnfCore.R5Aux.const_of_tag hte
    obtain ⟨hnd, ⟨lus, hlus⟩, hn32, hus32, hpk⟩ := ConLecheX86.F2.Prove.UwL.viewE_const2 hok hvhd
    have hu4 : (Node.e (NodeE.const nm lsu)).units = 8 := by simp [Node.units, Node.small, Node.words]
    have hd3 : hd + 3 < x.x.img.us.length := by lia
    have hnmv : x.x.img.us.getD (hd + 2) 0#32 = BitVec.ofNat 32 nm := by
      have h1 := ConLecheX86.Prove.Store.u64At_low x.x.img.us (hd + 2)
      rw [hpk] at h1
      apply BitVec.eq_of_toNat_eq
      rw [show (0#32 : BitVec 32) = 0 from rfl, ← h1, BitVec.toNat_ofNat]
      simp only [pack, BitVec.toNat_ofNat]
      lia
    have hrdi1 : (BitVec.setWidth 64 (x.x.img.us.getD (rdx.toBitVec.toNat + 2) 0#32)).toNat = nm := by
      rw [hrdx', hnmv, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn32,
        Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hn32 (by decide))]
    obtain ⟨vN, hvN⟩ := hnd
    have hnw5 := ConLecheX86.F2.Prove.Env.name_word_lt_nat hok hvN
    have hb4 : (BitVec.setWidth 64 (x.x.img.us.getD (rdx.toBitVec.toNat + 2) 0#32)).toNat + 4 <
        x.x.img.us.length := by rw [hrdi1]; lia
    have henv : ConLecheX86.F2.Prove.Env.EnvRep x.σ.store x.fe x.x.img x.x.env := hrep.2.2.1.rep
    have hbpE : (BitVec.setWidth 64 (BitVec.setWidth 32 rdx.toBitVec)).toNat = hd := zext32 hrdx' hw32
    rw [h14, h15]
    rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells x.S x.B x.x.env = EnvCells x.S x.x.env from rfl]
    simp only [EnvCells]
    rw [← h14, ← h15]
    xnorm
    refine ConLecheX86.F2.Store.Given.wpS_units (B := s0.regs.r15.toBitVec) (us := x.x.img.us) (by xent) hB (fun hU' => ?_)
    obtain ⟨rd1, ra1⟩ := hU'.unit rdx.toBitVec 8 2 rfl (by lia)
    obtain ⟨rd2, ra2⟩ := hU'.unit (BitVec.setWidth 64 (x.x.img.us.getD (rdx.toBitVec.toNat + 2) 0#32)) 16 4 rfl hb4
    xrun hk
    ·
      rename_i hnz
      have hrdEb : RdOK (s0.regs.r14.toBitVec + 1248#64) 8 := by
        refine RdOK.within (RdOK.of_wr hWr) ?_
        rw [X86WP.bv_add_sub_cancel_left]
        simp only [BitVec.toNat_ofNat]
        lia
      xrun hk
      rw [hrdi1] at hnz
      obtain ⟨c, hfv, hcr⟩ := ConLecheX86.Hand.Prove.Env.FindInline.crecAt henv hvN rfl hnz
      xcut (.efk s0 kk hd nm lsu c x.φ)
      · refine ⟨hpre0, ⟨by first | rfl | ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), hrbx, h14, h15, rfl, Kept.intro⟩, hbpE, hr12, hnum, hfn, hvhd, hfv,
          ?_, Nat.le_refl _⟩
        simp only [hrdi1]
        exact hcr
      · simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2, Fr]
        rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells x.S x.B x.x.env = EnvCells x.S x.x.env
          from rfl]
        simp only [EnvCells]
        rw [← h14, ← h15]
        xsep hm
      all_goals lia
    ·
      rw [h14, h15]
      refine wpS_callEnvFind W (by xtgt) hEF x x.x x.σ x.φ emp nm ?_ h14 h15 hrdi1 ⟨vN, hvN⟩ hrep
        (by have hft : fuelTop = 4611686018427387904 := rfl; lia) hacc0 hareaC hlo8C halC rfl ?_ ?_
        (F := Fr s0.regs.rsp.toBitVec ra.toBitVec s0.regs.r13.toBitVec s0.regs.r12.toBitVec
          s0.regs.rbp.toBitVec s0.regs.rbx.toBitVec R)
      · simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2, Fr]
        rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells x.S x.B x.x.env = EnvCells x.S x.x.env
          from rfl]
        simp only [EnvCells]
        rw [← h14, ← h15]
        xent
      · intro s2 φ2 hφ2 hans hdi2 h92 h102 h112
        cases hfv : x.fe.findV x.σ.store nm with
        | none =>
          simp only [FindAns, hfv] at hans
          obtain ⟨hrax0, hrdx0⟩ := hans
          refine wpS_rax_rdx hrax0 hrdx0 ?_
          simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2, Fr]
          rw [← h14, ← h15]
          xrun hk
          xend
          refine ret_out W none x.σ x.x φ2 hsp h40 rfl rfl hsaved hkept
            ⟨ud_nodefn hfn hvhd (by intro cv a b hc; rw [hfv] at hc; cases hc), rfl, hrep,
              ConLecheX86.F2.Prove.F7.KGeom.refl _, Store.Ext.refl _, hφ2, fun _ _ _ => rfl⟩ hm ?_
          simp only [KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
          rw [← h14, ← h15]
          xent
        | some c =>
          simp only [FindAns, hfv] at hans
          have hne0 := ConLecheX86.F2.Prove.Env.CRecAt.rax_ne_zero henv hans
          xrun hk
          xcut (.efk s0 kk hd nm lsu c φ2)
          · exact ⟨hpre0, ⟨by first | rfl | ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), hrbx, h14, h15, rfl, Kept.intro⟩, hbpE, hr12, hnum, hfn, hvhd,
              hfv, hans, hφ2⟩
          · first | exact hm | xsep hm
          all_goals lia
      · intro ra' a' s'' hg hm'
        exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of (ConLecheX86.F2.Prove.F7.KView.withEnv W) hg hsaved.2.2.2.2.1
          hsaved.2.2.2.2.2 hkept (any_drop hm' (by simp only [Fr]; xent))))
  ·
    xrun hk
    have hne : (BitVec.setWidth 8 (x.x.img.us.getD rdx.toBitVec.toNat 0#32) == 4#8) = false := by
      assumption
    have hnc : ∀ nm us, vhd ≠ .const nm us := by
      intro nm us hc
      subst hc
      have h4 := tag32u x.x.img.us rdx.toBitVec.toNat
      rw [hrdx', htag] at h4
      have h4' : BitVec.setWidth 8 (x.x.img.us.getD hd 0#32) = 4#8 := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_setWidth] at h4
        have hlt := (BitVec.setWidth 8 (x.x.img.us.getD hd 0#32)).isLt
        rw [BitVec.toNat_ofNat]
        simp only [tagOf] at h4
        lia
      rw [hrdx', h4'] at hne
      exact absurd hne (by decide)
    xend
    refine ret_out W none x.σ x.x x.φ hsp h40 rfl rfl hsaved hkept
      ⟨ud_notconst hfn hvhd hnc, rfl, hrep, ConLecheX86.F2.Prove.F7.KGeom.refl _, Store.Ext.refl _,
        Nat.le_refl _, fun _ _ _ => rfl⟩ hm ?_
    simp only [KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
    rw [← h14, ← h15]
    xent

set_option maxHeartbeats 40000000 in
/-- The found case of `env_find`'s path at `unfold_def__ef_k`: the kind test, the lps-count test, `const_val_at`,
then `tail79`. -/
theorem r_efk {k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F7.U79.UnfoldD.code k) (nd nu : Nat)
    (hnd : nd ≤ 65536) (hnu : 128 ≤ nu)
    (hCV : (ConLecheX86.F2.Prove.F5c.constValAtK (ConLecheX86.F2.Prove.F7.KView.withEnv W)).Meets 0
      (Kraken.Labels.label! "const_val_at"))
    (hV : TablesKeep2 (ConLecheX86.F2.Prove.F7.KView.withEnv W).T)
    (hmk : ConLecheX86.F2.Prove.Store.MkApp.mkAppC2.Meets nd (Kraken.Labels.label! "st_mk_app"))
    (hW : ConLecheX86.Hand.Prove.F7.CvHit.CvT9 W)
    (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) Handle) (R : SepProp) (ra : Int64) (t : MachineData)
    (s0 : MachineData) (kk hd nm lsu : Nat) (c : CInfoH) (φ2 : Nat) :
    (cuts5 W nu x R ra t).Region ((ConLecheX86.F2.Prove.F7.Whnf.udC (ConLecheX86.F2.Prove.F7.KView.withEnv W) nu).Outcome 0 x R ra t)
      (.efk s0 kk hd nm lsu c φ2) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf0, hkept, hal, ⟨h14e, h15e, ⟨hdi, hlive⟩, hrep, hφn, hφt, hlo, hneed⟩,
    ⟨hacc, -, harea⟩⟩, ⟨hrsp, hrbx, h14, h15, hdfc, -⟩, hrbp, hr12, hnum, hfn, hvhd, hfv, hans, hφ2⟩ := hpre
  have hacc0 := hacc
  obtain ⟨hsA, htA, heA, hhA, hkA⟩ := hacc
  have hok := hrep.1
  have henv : ConLecheX86.F2.Prove.Env.EnvRep x.σ.store x.fe x.x.img x.x.env := hrep.2.2.1.rep
  obtain ⟨base, ws, lim, o, ob, Rest, hraxv, hob, hrdxv, hcr, hlim, hb64, hrd, hcells⟩ :=
    ConLecheX86.F2.Prove.UwL.crec_split2 x.S henv heA hans
  refine wpS_rax_rdx hraxv hrdxv ?_
  obtain ⟨⟨rax, rbx, rcx, rdx, rsi, rdi, ⟨rspb⟩, rbp, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    zmms, status, df, dmem⟩ := s
  simp only at hrsp hrbx h14 h15 hdfc hrbp hr12
  have e14 : r14 = s0.regs.r14 := UInt64.toBitVec_inj.mp (h14.trans h14e.symm)
  have e15 : r15 = s0.regs.r15 := UInt64.toBitVec_inj.mp (h15.trans h15e.symm)
  subst hrsp hdfc e14 e15
  have hS := hsA.state
  rw [← h14] at hS
  have hneed' : x.lo.toNat + nu ≤ s0.regs.rsp.toBitVec.toNat := hneed
  have h40 : x.lo.toNat + 40 ≤ s0.regs.rsp.toBitVec.toNat := by lia
  have h48 : x.lo.toNat + 48 ≤ s0.regs.rsp.toBitVec.toNat := by lia
  have hfr : StackAt 40 s0.regs.rsp.toBitVec := harea.guard h40
  obtain ⟨hfrR, hfrW⟩ := hfr
  have hareaC : StackArea x.lo (s0.regs.rsp.toBitVec - 40#64 - 8#64) := by
    rw [sub40_8 _ (by lia)]; exact harea.below (by lia)
  have hlo8C : x.lo.toNat + 8 ≤ (s0.regs.rsp.toBitVec - 40#64).toNat := by
    rw [sub40_nat _ (by lia)]; lia
  have halC : (s0.regs.rsp.toBitVec - 40#64).toNat % 16 = 0 := sub40_al _ (by lia) hal
  obtain ⟨htag, hfl, h2h, hend, hw32⟩ := live_facts2 hok hvhd
  have hB : RdOK s0.regs.r15.toBitVec (4 * x.x.img.us.length) := by
    rw [h15]; exact hsA.2.1
  have hkk : kk ≤ x.a := numArgs_le x.a hnum
  have hWr : WrOK s0.regs.r14.toBitVec 4096 := hS
  obtain ⟨hnd, ⟨lus, hlus⟩, hn32, hus32, hpk⟩ := ConLecheX86.F2.Prove.UwL.viewE_const2 hok hvhd
  have hu4 : (Node.e (NodeE.const nm lsu)).units = 8 := by simp [Node.units, Node.small, Node.words]
  have hd3 : hd + 3 < x.x.img.us.length := by lia
  have hz : BitVec.setWidth 64 (BitVec.setWidth 32 rbp.toBitVec) = rbp.toBitVec := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hrbp]
    lia
  have ho6 : o + 6 ≤ lim := hcr.1
  have hows : o + 6 ≤ ws.length := by lia
  have hidx0 : (ob * 8#64).toNat / 8 = o := by
    rw [BitVec.toNat_mul, hob, BitVec.toNat_ofNat]; lia
  have hidxo : (ob * 8#64).toNat / 8 < ws.length := by rw [hidx0]; lia
  simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2, Fr]
  rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells x.S x.B x.x.env = EnvCells x.S x.x.env from rfl, hcells]
  rw [← h14, ← h15]
  xnorm
  refine ConLecheX86.F2.Store.Given.wpS_units (B := s0.regs.r15.toBitVec) (us := x.x.img.us) (by xent) hB (fun hU => ?_)
  have eK : (base + ob * 8#64 - base).toNat = 8 * o := by
    rw [X86WP.bv_add_sub_cancel_left, BitVec.toNat_mul, hob, BitVec.toNat_ofNat]; lia
  have eH : (base + ob * 8#64 + 12#64 - base).toNat = 8 * (o + 1) + 4 := by
    rw [BitVec.add_assoc, X86WP.bv_add_sub_cancel_left, BitVec.toNat_add, BitVec.toNat_mul, hob, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat]; lia
  refine ConLecheX86.F2.Store.Given.wpS_rd (w := .W8) (v := BitVec.setWidth 8 (ws.getD ((ob * 8#64).toNat / 8) 0#64))
    (by rw [hidx0]; exact ConLecheX86.F2.Store.Given.wd_b (a := base) (ws := ws) (by xent) eK (by lia)) (fun rdk => ?_)
  have rak : RdOK (base + ob * 8#64) 1 := ConLecheX86.F2.Store.Given.wd_acc hrd eK (by lia)
  xstep 5
  rotate_left 1
  ·
    have hk2 : BitVec.setWidth 8 (ws.getD ((ob * 8#64).toNat / 8) 0#64) = 2#8 := by assumption
    have hck : ckOf c = 2 := ck_eq (k := 2) hob (by lia) hcr hk2 (by decide)
    obtain ⟨cv, av, bv, rfl⟩ := ConLecheX86.Prove.Env.ckOf_eq_defn.mp hck
    have hplist : ListAt ws lim (fld (ws.getD (o + 1) 0) 32 32) cv.lps := hcr.2.2.1
    have hpv : (BitVec.setWidth 64 (BitVec.setWidth 32
        (ws.getD (ob.toNat + 1) 0#64 >>> 32))).toNat = fld (ws.getD (o + 1) 0) 32 32 := by
      rw [hob]; exact hi32_fld _
    have hple := hplist.1
    have hidxp : (BitVec.setWidth 64 (BitVec.setWidth 32
        (ws.getD (ob.toNat + 1) 0#64 >>> 32)) * 8#64).toNat / 8 < ws.length := by
      rw [ConLecheX86.Prove.F5.Spine.idx0 hpv (fld_lt32 _ _)]
      exact lt_of_listAt hple hlim
    have hidxc1 : (ob * 8#64 + 12#64).toNat / 8 = o + 1 := idx12 hob (by lia)
    have hidxc1b : (ob * 8#64 + 12#64).toNat / 8 < ws.length := by rw [hidxc1]; lia
    have hXlt : (BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD (ob.toNat + 1) 0#64 >>> 32))).toNat
        < 2 ^ 32 := by
      rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth]; lia
    have hrdl : RdOK (base + BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD (ob.toNat + 1) 0#64 >>> 32))
        * 8#64) 4 := by
      refine hrd.within ?_
      rw [show base + BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD (ob.toNat + 1) 0#64 >>> 32)) * 8#64
        - base = BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD (ob.toNat + 1) 0#64 >>> 32)) * 8#64
        by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      rw [BitVec.toNat_mul, BitVec.toNat_ofNat] at hidxp ⊢
      lia
    have hbp : (BitVec.setWidth 64 (BitVec.setWidth 32 rbp.toBitVec)).toNat = hd := by rw [hz]; exact hrbp
    have hcx := ConLecheX86.F2.Prove.UwL.rcx_lsu (us := x.x.img.us) hbp hpk hn32 hus32
    rw [hz] at hcx
    obtain ⟨hlw, hlsN, hlu4⟩ := ConLecheX86.F2.Prove.UwL.viewLs_len2 hok hlus
    have hlsb : (BitVec.setWidth 64 (x.x.img.us.getD (rbp.toBitVec.toNat + 3) 0#32)).toNat + 8 / 4 + 1 <
        x.x.img.us.length := by
      rw [hcx]; exact ConLecheX86.F2.Prove.UwL.lsb_of hlsN hlu4
    have hlusb : lus.length < 2 ^ 64 :=
      lt64_of_lt33 (ConLecheX86.F2.Prove.UwL.viewLs_len_lt2 hok hlus)
    have hlpsb : cv.lps.length < 2 ^ 64 := lps_lt hple hlim hb64
    have hlpsv : (BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD (BitVec.toNat
        (BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD (ob.toNat + 1) 0#64 >>> 32)) * 8#64)
          / 8) 0#64))).toNat = cv.lps.length := by
      rw [ConLecheX86.Prove.F5.Spine.idx0 hpv (fld_lt32 _ _), lo32_fld]
      exact hplist.2.1
    have harena : u64At x.x.img.us ((BitVec.setWidth 64 (x.x.img.us.getD (rbp.toBitVec.toNat + 3)
        0#32)).toNat + 2) =
        BitVec.ofNat 64 lus.length := by rw [hcx]; exact hlw
    have hlsl : x.σ.store.lsLen? lsu = some lus.length := by
      simp only [Store.lsLen?, hlus, Option.map_some]
    obtain ⟨rd1, ra1⟩ := hU.unit rbp.toBitVec 12 3 rfl (by rw [hrbp]; exact hd3)
    refine ConLecheX86.F2.Store.Given.wpS_rd (w := .W32) (v := BitVec.setWidth 32 (ws.getD (ob.toNat + 1) 0#64 >>> 32))
      (ConLecheX86.F2.Store.Given.wd_hi (a := base) (ws := ws) (by xent) (by rw [hob]; exact eH) (by rw [hob]; lia)) (fun rd2 => ?_)
    have ra2 : RdOK (base + ob * 8#64 + 12#64) 4 := ConLecheX86.F2.Store.Given.wd_acc hrd eH (by lia)
    have eL : (base + (BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD (ob.toNat + 1) 0#64 >>> 32))) * 8#64 - base).toNat = 8 * (((BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD (ob.toNat + 1) 0#64 >>> 32))) * 8#64).toNat / 8) := by
      rw [X86WP.bv_add_sub_cancel_left, BitVec.toNat_mul, BitVec.toNat_ofNat]; lia
    refine ConLecheX86.F2.Store.Given.wpS_rd (w := .W32) (v := BitVec.setWidth 32 (ws.getD (((BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD (ob.toNat + 1) 0#64 >>> 32))) * 8#64).toNat / 8) 0#64))
      (ConLecheX86.F2.Store.Given.wd_lo (a := base) (ws := ws) (by xent) eL hidxp) (fun rd3 => ?_)
    obtain ⟨rd4, ra4⟩ := hU.pair (BitVec.setWidth 64 (x.x.img.us.getD (rbp.toBitVec.toNat + 3) 0#32)) 8 2 rfl hlsb
    xstep
    ·
      rename_i hcmp
      have hne : lus.length ≠ cv.lps.length := len_ne harena hlpsv hlusb hlpsb hcmp
      clear hcmp
      xrun hk
      xend
      refine ret_out W none x.σ x.x φ2 hsp h40 rfl rfl hsaved hkept
        ⟨ud_lps hfn hvhd hfv hlsl hne, rfl, hrep, ConLecheX86.F2.Prove.F7.KGeom.refl _, Store.Ext.refl _, hφ2, fun _ _ _ => rfl⟩ hm ?_
      simp only [KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
      rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells x.S x.B x.x.env = EnvCells x.S x.x.env from rfl,
        hcells]
      rw [← h14, ← h15]
      xent
    ·
      rename_i hcv
      have heq : lus.length = cv.lps.length :=
        len_eq harena hlpsv hlusb hlpsb (beq_iff_eq.mpr (by assumption))
      have hl : x.σ.store.lsLen? lsu = some cv.lps.length := by rw [hlsl, heq]
      have hw0 : ConLecheX86.F2.Prove.Kept.cvalRead x.x.img.us hd ≠ 0 := by
        rw [hbp] at hcv
        intro h0
        have h0' : x.x.img.us.getD (hd + 7) 0#32 = 0#32 :=
          BitVec.eq_of_toNat_eq (by simpa [ConLecheX86.F2.Prove.Kept.cvalRead] using h0)
        rw [h0'] at hcv
        exact absurd hcv (by decide)
      have hu_rax : (BitVec.setWidth 64 (x.x.img.us.getD ((BitVec.setWidth 64 (BitVec.setWidth 32
          rbp.toBitVec)).toNat + 7) 0#32)).toNat = ConLecheX86.F2.Prove.Kept.cvalRead x.x.img.us hd := by
        rw [hbp, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]; rfl
      obtain ⟨hres1, hlv, hrep1, hgeom1, hext1, hpk1⟩ :=
        ConLecheX86.Hand.Prove.F7.CvHit.cvHit_model (ConLecheX86.Hand.Prove.F7.CvHit.cvT9_withEnv hW)
          (re x x.x x.σ φ2 (⟨hd⟩ : ConLecheX86.Prove.F5c.CK)) hrep hvhd hw0
      simp only [re] at hres1 hlv hrep1 hgeom1 hext1 hpk1
      have hb0k := cvk_infix hk
      refine X86WP.Loop.exit_goto_at hb0k (X86WP.Loop.label_head (l := "unfold_def__cv_k") hb0k rfl) rfl ?_
      refine wpS_conseq (M' := SepProp.Satisfies (KAt (ConLecheX86.F2.Prove.F7.KView.withEnv W)
          (re x x.x x.σ φ2 (⟨hd⟩ : ConLecheX86.Prove.F5c.CK)) x.x φ2 emp (s0.regs.rsp.toBitVec - 40#64)
          (Fr s0.regs.rsp.toBitVec ra.toBitVec s0.regs.r13.toBitVec s0.regs.r12.toBitVec
            s0.regs.rbp.toBitVec s0.regs.rbx.toBitVec R))) (fun m hm => SepProp.Satisfies.mono ?_ hm) ?_
      · simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2, re, Fr]
        rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells x.S x.B x.x.env = EnvCells x.S x.x.env from rfl,
          hcells]
        rw [← h14, ← h15]
        xent
      · refine wpS_label (l := "unfold_def__cv_k") (rest := ConLecheX86.Hand.Prove.F7.U79.Unfold.b0t455) ?_
        exact ConLecheX86.Hand.Prove.F7.U79.Unfold.tail79 W hk nd nu ‹nd ≤ 65536› hnu hV hmk x R ra t s0 hsp hsaved hkept hal h14e h15e
          hlive hφt hlo hneed' harea hacc0 hnum hfn hvhd hfv hl hφ2 hres1 hlv hrep1 hgeom1
          hext1 (Nat.le_refl _) hpk1 _ rfl hr12 hrbx hu_rax h14 h15 rfl Kept.intro
    ·
      have heq : lus.length = cv.lps.length :=
        len_eq harena hlpsv hlusb hlpsb (beq_iff_eq.mpr (by assumption))
      have hl : x.σ.store.lsLen? lsu = some cv.lps.length := by rw [hlsl, heq]
      rw [h14, h15]
      refine wpS_callK (ConLecheX86.F2.Prove.F7.KView.withEnv W) (by xtgt) hCV
        (re x x.x x.σ φ2 (⟨hd⟩ : ConLecheX86.Prove.F5c.CK)) ?_ h14 h15
        ⟨hbp, nm, lsu, hvhd⟩ hrep (Nat.le_trans hφ2 hφn)
        (Nat.le_trans hφ2 hφt) hlo ?_ hacc0 trivial hareaC halC rfl ?_ ?_
        (F := Fr s0.regs.rsp.toBitVec ra.toBitVec s0.regs.r13.toBitVec s0.regs.r12.toBitVec
          s0.regs.rbp.toBitVec s0.regs.rbx.toBitVec R)
      · simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2, re, Fr]
        rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells x.S x.B x.x.env = EnvCells x.S x.x.env from rfl,
          hcells]
        rw [← h14, ← h15]
        xent
      · exact need_sub40 hneed' (by lia) (by lia)
      · intro s3 v σ1 x1 φ1 hres1 hrax1 hrep1 hgeom1 hext1 hφ1 hext1_pk
        simp only [re] at hres1 hrax1 hrep1 hgeom1 hext1 hφ1 hext1_pk
        have hax : x.a < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep.1.wf2 hlive
        refine X86WP.Loop.nil_goto_at (cvk_infix hk) rfl ?_
        refine wpS_label (l := "unfold_def__cv_k") (rest := ConLecheX86.Hand.Prove.F7.U79.Unfold.b0t455) ?_
        exact ConLecheX86.Hand.Prove.F7.U79.Unfold.tail79 W hk nd nu ‹nd ≤ 65536› hnu hV hmk x R ra t s0 hsp hsaved hkept hal h14e h15e
          hlive hφt hlo hneed' harea hacc0 hnum hfn hvhd hfv hl hφ2 hres1 hrax1.2 hrep1 hgeom1
          hext1 hφ1 hext1_pk _ rfl hr12 hrbx hrax1.1 h14 h15 rfl Kept.intro
      · intro ra' a' s'' hg hm'
        exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of (ConLecheX86.F2.Prove.F7.KView.withEnv W) hg hsaved.2.2.2.2.1
          hsaved.2.2.2.2.2 hkept (any_drop hm' (by simp only [Fr]; xent))))
  ·
    xrun hk
    have hkne : (BitVec.setWidth 8 (ws.getD ((ob * 8#64).toNat / 8) 0#64) == 2#8) = false := by
      assumption
    have hck : ckOf c ≠ 2 := ck_ne hob (by lia) hcr hkne (by decide)
    xend
    refine ret_out W none x.σ x.x φ2 hsp h40 rfl rfl hsaved hkept
      ⟨ud_nodefn hfn hvhd ?_, rfl, hrep, ConLecheX86.F2.Prove.F7.KGeom.refl _, Store.Ext.refl _, hφ2, fun _ _ _ => rfl⟩ hm ?_
    · intro cv a b hc
      rw [hfv] at hc
      have hcd : c = .defnInfo cv a b := by injection hc
      exact absurd (ConLecheX86.Prove.Env.ckOf_eq_defn.mpr ⟨cv, a, b, hcd⟩) hck
    · simp only [KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
      rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells x.S x.B x.x.env = EnvCells x.S x.x.env from rfl,
        hcells]
      rw [← h14, ← h15]
      xent

/-! ## The text meets its contract -/

end ConLecheX86.F2.Prove.F7.UnfoldDef
