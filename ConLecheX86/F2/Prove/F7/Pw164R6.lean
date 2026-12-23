import ConLecheX86.F2.Prove.F7.Pw164Base
import ConLecheX86.F2.Prove.F7.Pw164Facts
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.TableLemmas
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Prove.F5.Spine2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Gen.HideBV
import ConLecheX86.Prove.F7.Pw164R6
import X86WP.Heap.Store

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.F2.Prove.F7.PropPw

namespace ConLecheX86.F2.Prove.F7.Pw164

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.Pw164 ConLecheX86.Prove.F7.Pw164.Uw6
open_if_ns ConLecheX86.F2.Prove.F7

namespace Uw6

section
variable [XHost]

/-- **ENV's words**: one word list at `e.eb`, the decoded prefix below `e.et ≤ |ews|`. -/
theorem envWords {st : Store} {V : EnvV} {img : StoreImg2} {e : EnvImg}
    (hr : ConLecheX86.F2.Prove.Env.EnvRep st V img e) (ha : EnvAcc e) :
    e.et ≤ e.ews.length ∧ WrOK e.eb (8 * e.ews.length) ∧ e.eb.toNat + 8 * e.ews.length ≤ 2 ^ 64 ∧
      ∀ S, EnvCells S e ⊢ (e.eb ↦₆₄* e.ews) ∗ anyHeap :=
  ⟨hr.et_le, ha.1, hr.eb_geom.2, fun _ => by
    unfold EnvCells
    repeat (first | exact anyHere | exact anyLast | apply anySkip)⟩

/-- ENV's word list out of a memory assertion that holds the environment's cells. -/
theorem envWordsAt {st : Store} {V : EnvV} {img : StoreImg2} {e : EnvImg} {S : BitVec 64} {P F : SepProp}
    (hP : P ⊢ EnvCells S e ∗ F) (hr : ConLecheX86.F2.Prove.Env.EnvRep st V img e) (ha : EnvAcc e) :
    P ⊢ (e.eb ↦₆₄* e.ews) ∗ anyHeap :=
  anyChain (SepProp.entails_trans hP anyHere) ((envWords hr ha).2.2.2 S)

/-- **The record area's words**: the other list `EnvCells` holds, at `e.rb`. -/
theorem rWords {st : Store} {V : EnvV} {img : StoreImg2} {e : EnvImg}
    (hr : ConLecheX86.F2.Prove.Env.EnvRep st V img e) (ha : EnvAcc e) :
    e.rt ≤ e.rws.length ∧ WrOK e.rb (8 * e.rws.length) ∧ e.rb.toNat + 8 * e.rws.length < 2 ^ 64 ∧
      ∀ S, EnvCells S e ⊢ (e.rb ↦₆₄* e.rws) ∗ anyHeap :=
  ⟨hr.rt_le, ha.2.2.2, hr.rb_geom.2, fun _ => by
    unfold EnvCells
    repeat (first | exact anyHere | exact anyLast | apply anySkip)⟩

/-- The record area's word list out of a memory assertion that holds the environment's cells. -/
theorem rWordsAt {st : Store} {V : EnvV} {img : StoreImg2} {e : EnvImg} {S : BitVec 64} {P F : SepProp}
    (hP : P ⊢ EnvCells S e ∗ F) (hr : ConLecheX86.F2.Prove.Env.EnvRep st V img e) (ha : EnvAcc e) :
    P ⊢ (e.rb ↦₆₄* e.rws) ∗ anyHeap :=
  anyChain (SepProp.entails_trans hP anyHere) ((rWords hr ha).2.2.2 S)

end

end Uw6

/-! ## The name handle of a const node, over units -/

/-- **The name handle of a const node, in the form the stepper leaves it**: what
`movl 8(%r15,%rdi,4), %edi` of `prop_pw__uw_hd` puts into `rdi` (the low unit of the field word
`u64At us (h + 2) = pack nh ush`). -/
theorem name_of_const {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {r : BitVec 64}
    {h nh ush : Nat} (hr : r.toNat = h) (hv : st.viewE? h = some (.const nh ush)) :
    (BitVec.setWidth 64 (img.us.getD (r.toNat + 2) 0#32)).toNat = nh := by
  obtain ⟨-, hpk, -, -, h32⟩ := live_facts2 hok hv
  obtain ⟨hn, hu⟩ := const_kids hok.wf hv
  have hpkd : u64At img.us (h + 2) = pack nh ush := hpk
  have hn32 : nh < 2 ^ 32 := by (try simp only [handle_eq] at hn h32 ⊢); omega
  have hu32 : ush < 2 ^ 32 := by (try simp only [handle_eq] at hu h32 ⊢); omega
  exact ldPkLoU hr hpkd hn32 hu32

/-! ## One step of the unwrap, as the cut invariants -/

section Step

variable {fe : EnvV} {σ : RState} {g : Except Stop (Option PropWhen × RState)}

/-- **An arm that stops**: the unwrap answers its own argument, so what is left is the peel's `aUW` on it. -/
theorem uw_done_of_run {ee : Handle} {f k : Nat} {md : Mode} {inn : Option (List Handle × Handle)}
    (hinv : g = ((unwrapIdDefsH fe f ee >>= aUW fe k) >>= PK md inn) σ)
    (hu : unwrapIdDefsH fe f ee σ = .ok (ee, σ)) :
    g = (aUW fe k ee >>= PK md inn) σ := by
  rw [hinv, bind_assoc_run, bind_run hu]

/-- **The arm `cmpl $4, %eax; jne prop_pw__uw_done` of `prop_pw__uw_hd`**: the head of the spine is not a
const node. -/
theorem uw_done_nconst {ee hd : Handle} {f k : Nat} {v : NodeE} {md : Mode}
    {inn : Option (List Handle × Handle)} (hf : 1 ≤ f)
    (hinv : g = ((unwrapIdDefsH fe f ee >>= aUW fe k) >>= PK md inn) σ)
    (ha : Red.appFnS σ.store ee = some hd) (hv : σ.store.viewE? hd = some v)
    (hne : tagOf (.e v) ≠ 4) :
    g = (aUW fe k ee >>= PK md inn) σ := by
  obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
  refine uw_done_of_run hinv (uw_nconst ha hv ?_)
  rintro c us rfl
  exact hne rfl

/-- **The arm `testq %rax, %rax; jne` of `prop_pw__uw_slow`, not taken**: the view finds nothing for the head's
name, so the unwrap step is over. -/
theorem uw_done_ndefn {ee hd c us : Handle} {f k : Nat} {md : Mode}
    {inn : Option (List Handle × Handle)} (hf : 1 ≤ f)
    (hinv : g = ((unwrapIdDefsH fe f ee >>= aUW fe k) >>= PK md inn) σ)
    (ha : Red.appFnS σ.store ee = some hd) (hv : σ.store.viewE? hd = some (.const c us))
    (hnd : ∀ cv v h, fe.findV σ.store c ≠ some (.defnInfo cv v h)) :
    g = (aUW fe k ee >>= PK md inn) σ := by
  obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
  exact uw_done_of_run hinv (uw_ndefn ha hv hnd)

/-- **The step, with fuel left**: the unwrap at `f + 1` on `ee` is the unwrap at `f` on the argument. -/
theorem uw_step_uw {ee ee' : Handle} {f k : Nat} {md : Mode} {inn : Option (List Handle × Handle)}
    (hinv : g = ((unwrapIdDefsH fe (f + 1) ee >>= aUW fe k) >>= PK md inn) σ)
    (hu : unwrapIdDefsH fe (f + 1) ee σ = unwrapIdDefsH fe f ee' σ) :
    g = ((unwrapIdDefsH fe f ee' >>= aUW fe k) >>= PK md inn) σ := by
  rw [hinv]
  exact bind_congr (bind_congr hu)

end Step

/-! ## The inner table of one unwrap step -/

section Inner

variable [XHost] (W : KView) (nd : Nat) (x : KArgs (KView.withEnv W) HE) (t : MachineData)

/-- What every inner cut of one unwrap step keeps. -/
def IKeep (φc : Nat) (ee : Handle) (f k : Nat) (inn : Option (List Handle × Handle)) (md : Mode)
    (s : MachineData) : Prop :=
  Hot W nd x t φc s ∧ s.regs.rsi.toBitVec.toNat = ee ∧ s.regs.r10.toBitVec.toNat = k ∧ k < 2 ^ 32 ∧
    s.regs.r11.toBitVec.toNat = f ∧ 1 ≤ f ∧ f ≤ 4 ∧ LiveE x.σ.store ee ∧
    OutOK x.fe x.σ x.a.e md s.regs.r8.toBitVec ∧ InOK x.fe x.σ inn s.regs.r9.toBitVec

/-- What the labels after the inline find carry. -/
def IFind (ee vv : Handle) (args : List Handle) : Prop :=
  ∃ hd c us cv hint, Red.appFnS x.σ.store ee = some hd ∧
    x.σ.store.viewE? hd = some (.const c us) ∧
    x.fe.findV x.σ.store c = some (.defnInfo cv vv hint) ∧
    Red.appArgsAccS x.σ.store ee [] = some args

/-- `prop_pw__uw_app`: the spine walk. -/
def PreIApp (φc : Nat) (ee : Handle) (f k : Nat) (inn : Option (List Handle × Handle)) (md : Mode)
    (cur : Handle) (c : Nat) (s : MachineData) : Prop :=
  IKeep W nd x t φc ee f k inn md s ∧ s.regs.rdi.toBitVec.toNat = cur ∧
    (∃ fn a, x.σ.store.viewE? cur = some (.app fn a)) ∧ s.regs.rcx.toBitVec.toNat = c ∧
    c + cur < 2 ^ 32 ∧ Red.appFnS x.σ.store ee = Red.appFnS x.σ.store cur ∧
    Red.numArgsS x.σ.store ee 0 = (Red.numArgsS x.σ.store cur 0).map (· + c) ∧
    Goal (KView.withEnv W) x = ((unwrapIdDefsH x.fe f ee >>= aUW x.fe k) >>= PK md inn) x.σ

/-- `prop_pw__uw_hd`: the head of the spine, its tag in `eax`, the argument count in `rcx`. -/
def PreIHd (φc : Nat) (ee : Handle) (f k : Nat) (inn : Option (List Handle × Handle)) (md : Mode)
    (hd : Handle) (v : NodeE) (args : List Handle) (s : MachineData) : Prop :=
  IKeep W nd x t φc ee f k inn md s ∧ s.regs.rdi.toBitVec.toNat = hd ∧
    Red.appFnS x.σ.store ee = some hd ∧ x.σ.store.viewE? hd = some v ∧
    BitVec.setWidth 32 s.regs.rax.toBitVec = BitVec.ofNat 32 (tagOf (.e v)) ∧
    Red.appArgsAccS x.σ.store ee [] = some args ∧ s.regs.rcx.toBitVec.toNat = args.length ∧
    Goal (KView.withEnv W) x = ((unwrapIdDefsH x.fe f ee >>= aUW x.fe k) >>= PK md inn) x.σ

/-- `prop_pw__uw_lp`: the λ walk. -/
def PreILp (φc : Nat) (ee : Handle) (f k : Nat) (inn : Option (List Handle × Handle)) (md : Mode)
    (vv : Handle) (args : List Handle) (cur : Handle) (kk : Nat) (s : MachineData) : Prop :=
  IKeep W nd x t φc ee f k inn md s ∧ IFind W x ee vv args ∧
    s.regs.rdi.toBitVec.toNat = cur ∧ (∃ tt bb, x.σ.store.viewE? cur = some (.lam tt bb)) ∧
    s.regs.rdx.toBitVec.toNat = kk ∧ s.regs.rcx.toBitVec.toNat = args.length ∧ kk + cur < 2 ^ 32 ∧
    lamProjH? 0 vv x.σ = lamProjH? kk cur x.σ ∧
    Goal (KView.withEnv W) x = ((unwrapIdDefsH x.fe f ee >>= aUW x.fe k) >>= PK md inn) x.σ

/-- `prop_pw__uw_lpe`: the λ walk is over, `eax` holds the tag of the node it stopped at. -/
def PreILpe (φc : Nat) (ee : Handle) (f k : Nat) (inn : Option (List Handle × Handle)) (md : Mode)
    (vv : Handle) (args : List Handle) (cur : Handle) (v : NodeE) (kk : Nat) (s : MachineData) : Prop :=
  IKeep W nd x t φc ee f k inn md s ∧ IFind W x ee vv args ∧
    s.regs.rdi.toBitVec.toNat = cur ∧ x.σ.store.viewE? cur = some v ∧ (∀ tt bb, v ≠ .lam tt bb) ∧
    BitVec.setWidth 32 s.regs.rax.toBitVec = BitVec.ofNat 32 (tagOf (.e v)) ∧
    s.regs.rdx.toBitVec.toNat = kk ∧ s.regs.rcx.toBitVec.toNat = args.length ∧ kk + cur < 2 ^ 32 ∧
    lamProjH? 0 vv x.σ = lamProjH? kk cur x.σ ∧
    Goal (KView.withEnv W) x = ((unwrapIdDefsH x.fe f ee >>= aUW x.fe k) >>= PK md inn) x.σ

/-- `prop_pw__uw_take`: `rdi` is the application node whose argument the step takes. -/
def PreITake (φc : Nat) (ee : Handle) (f k : Nat) (inn : Option (List Handle × Handle)) (md : Mode)
    (d fn a : Handle) (s : MachineData) : Prop :=
  IKeep W nd x t φc ee f k inn md s ∧ s.regs.rdi.toBitVec.toNat = d ∧
    x.σ.store.viewE? d = some (.app fn a) ∧
    Goal (KView.withEnv W) x = ((unwrapIdDefsH x.fe (f - 1) a >>= aUW x.fe k) >>= PK md inn) x.σ

/-- `prop_pw__uw_j`: the walk down to the argument. -/
def PreIJ (φc : Nat) (ee : Handle) (f k : Nat) (inn : Option (List Handle × Handle)) (md : Mode)
    (cur : Handle) (acc args : List Handle) (i jj : Nat) (s : MachineData) : Prop :=
  IKeep W nd x t φc ee f k inn md s ∧ s.regs.rdi.toBitVec.toNat = cur ∧
    s.regs.rax.toBitVec.toNat = i ∧ 1 ≤ i ∧ acc.length + i = jj ∧
    (∃ m, Red.numArgsS x.σ.store cur 0 = some m ∧ i < m) ∧
    Red.appArgsAccS x.σ.store cur acc = some args ∧
    Goal (KView.withEnv W) x =
      ((unwrapIdDefsH x.fe (f - 1) (args.getD (args.length - 1 - jj) ee) >>= aUW x.fe k) >>= PK md inn) x.σ

def PreIFnd (φc : Nat) (ee : Handle) (f k : Nat) (inn : Option (List Handle × Handle)) (md : Mode)
    (hd c us : Handle) (cst : CInfoH) (args : List Handle) (s : MachineData) : Prop :=
  IKeep W nd x t φc ee f k inn md s ∧ Red.appFnS x.σ.store ee = some hd ∧
    x.σ.store.viewE? hd = some (.const c us) ∧ x.fe.findV x.σ.store c = some cst ∧
    CRecAt x.x.env cst s.regs.rax.toBitVec s.regs.rdx.toBitVec ∧
    Red.appArgsAccS x.σ.store ee [] = some args ∧ s.regs.rcx.toBitVec.toNat = args.length ∧
    Goal (KView.withEnv W) x = ((unwrapIdDefsH x.fe f ee >>= aUW x.fe k) >>= PK md inn) x.σ

/-- `prop_pw__uw_slow`: the head's name is in `rdi` and the inline find missed, so `env_find` is called. -/
def PreISlw (φc : Nat) (ee : Handle) (f k : Nat) (inn : Option (List Handle × Handle)) (md : Mode)
    (hd c us : Handle) (args : List Handle) (s : MachineData) : Prop :=
  IKeep W nd x t φc ee f k inn md s ∧ s.regs.rdi.toBitVec.toNat = c ∧
    (∃ v, x.σ.store.node? c = some (.n v)) ∧ Red.appFnS x.σ.store ee = some hd ∧
    x.σ.store.viewE? hd = some (.const c us) ∧
    Red.appArgsAccS x.σ.store ee [] = some args ∧ s.regs.rcx.toBitVec.toNat = args.length ∧
    Goal (KView.withEnv W) x = ((unwrapIdDefsH x.fe f ee >>= aUW x.fe k) >>= PK md inn) x.σ

/-- The table of one unwrap step. Its end is the target of the region of `.uw`. -/
def icuts (R : SepProp) (ra : Int64) (ee : Handle) (f k : Nat)
    (inn : Option (List Handle × Handle)) (md : Mode) : Cuts ICut where
  lab
    | .app .. => "prop_pw__uw_app"
    | .hd .. => "prop_pw__uw_hd"
    | .slw .. => "prop_pw__uw_slow"
    | .fnd .. => "prop_pw__uw_found"
    | .lp .. => "prop_pw__uw_lp"
    | .lpe .. => "prop_pw__uw_lpe"
    | .jw .. => "prop_pw__uw_j"
    | .take .. => "prop_pw__uw_take"
  pre
    | .app cur c φc => PreIApp W nd x t φc ee f k inn md cur c
    | .hd hdh v args φc => PreIHd W nd x t φc ee f k inn md hdh v args
    | .slw hd c us args φc => PreISlw W nd x t φc ee f k inn md hd c us args
    | .fnd hd c us cst args φc => PreIFnd W nd x t φc ee f k inn md hd c us cst args
    | .lp vv args cur kk φc => PreILp W nd x t φc ee f k inn md vv args cur kk
    | .lpe vv args cur v kk φc => PreILpe W nd x t φc ee f k inn md vv args cur v kk
    | .jw cur acc args i jj φc => PreIJ W nd x t φc ee f k inn md cur acc args i jj
    | .take d fn a φc => PreITake W nd x t φc ee f k inn md d fn a
  mem
    | .app _ _ φc | .hd _ _ _ φc | .slw _ _ _ _ φc | .fnd _ _ _ _ _ φc | .lp _ _ _ _ φc
    | .lpe _ _ _ _ _ φc | .jw _ _ _ _ _ φc
    | .take _ _ _ φc => fun _ => SepProp.Satisfies (HotMem W x R ra t φc)
  meas
    | .app cur _ _ => fun _ => 7 * iph + cur
    | .hd .. => fun _ => 6 * iph
    | .slw .. => fun _ => 5 * iph
    | .fnd .. => fun _ => 4 * iph
    | .lp _ _ cur _ _ => fun _ => 3 * iph + cur
    | .lpe .. => fun _ => 2 * iph
    | .jw _ _ _ i _ _ => fun _ => iph + i
    | .take .. => fun _ => 0

end Inner

/-! ## The regions of the inner table -/

section Regions

variable [XHost] (W : KView)

/-- **`prop_pw__uw_take`**: the argument of `rdi` (unit `d+2`) becomes the term, the fuel falls by one; at fuel
0 the step's answer is settled (`prop_pw__uw_done`), otherwise the walk starts again at `prop_pw__uw`. -/
theorem r_i_take {kk : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.PropPw.code kk) (nd : Nat)
    (x : KArgs (KView.withEnv W) HE) (R : SepProp) (ra : Int64) (t : MachineData)
    (ee : Handle) (f k : Nat) (inn : Option (List Handle × Handle)) (md : Mode) (n : Nat)
    (hn : 5 * ph + pl k (512 + 32 * f) ≤ n) (d fn a : Handle) (φc : Nat) :
    (icuts W nd x t R ra ee f k inn md).Region
      ((cuts W nd x t R ra).Tgt ((propPwC W nd).Outcome 0 x R ra t) n) (.take d fn a φc) := by
  xenter hk
  obtain ⟨⟨hhot, hsi, h10, hk32, h11, hf1, hf4, hlee, h8, h9⟩, hdi, hvd, hmod⟩ := hpre
  obtain ⟨hsp, hdf, hkept, hsaved, h14, h15, hal, hneed, harea, hlim, hφt, hrep, hacc, hφc⟩ := hhot
  have hhot : Hot W nd x t φc s :=
    ⟨hsp, hdf, hkept, hsaved, h14, h15, hal, hneed, harea, hlim, hφt, hrep, hacc, hφc⟩
  have hB' : x.B = s.regs.r15.toBitVec := by rw [hsaved.2.2.2.2.2, h15]
  have hS' : x.S = s.regs.r14.toBitVec := by rw [hsaved.2.2.2.2.1, h14]
  have hB : RdOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := by
    rw [← hB']; exact RdOK.of_wr hacc.1.2.1
  obtain ⟨-, hfl, -, -, hd32⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hrep.1 hvd
  obtain ⟨hfnh, hah, hlfn, hla⟩ := ConLecheX86.Prove.F5.Spine.app_kids hrep.1.wf hvd
  have hfl' : x.x.img.us.getD (d + 1) 0 = BitVec.ofNat 32 fn ∧ x.x.img.us.getD (d + 2) 0 = BitVec.ofNat 32 a :=
    hfl
  have hspan : d + 3 ≤ x.x.img.us.length := viewE_span hrep.1 hvd
  have ha32 : a < 2 ^ 32 := by (try simp only [handle_eq] at hah hd32 ⊢); omega
  have hdlt : s.regs.rdi.toBitVec.toNat < x.x.img.us.length := by
    (try simp only [handle_eq] at hdi hspan ⊢); omega
  have hdlt2 : s.regs.rdi.toBitVec.toNat + 2 < x.x.img.us.length := by
    (try simp only [handle_eq] at hdi hspan ⊢); omega
  have hsia : (BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat = a :=
    ldU hdi hfl'.2 ha32
  simp only [HotMem, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
  simp only [hS', hB']
  have hr11 : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r11.toBitVec - 1#32)).toNat = f - 1 := by
    have h2 : s.regs.r11.toBitVec.toNat = f := h11
    simp only [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  xrunH hk stops ["prop_pw__uw", "prop_pw__uw_done"]
  case ht =>
    have hcond : (BitVec.setWidth 32 s.regs.r11.toBitVec == 1#32) = false := by assumption
    have hfne : f ≠ 1 := by
      intro he
      rw [he] at h11
      have he1 : BitVec.setWidth 32 s.regs.r11.toBitVec = 1#32 := by
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_setWidth, h11]
      rw [he1] at hcond
      simp at hcond
    refine exit_outer (C := cuts W nd x t R ra) (.uw a (f - 1) k inn md φc) rfl
      (fun m' hm' => ⟨?_, ?_, ?_⟩)
    · exact ⟨hhot, hsia, h10, hk32, hr11, by omega, by omega, hla, h8, h9, hmod⟩
    · show SepProp.Satisfies (HotMem W x R ra t φc) m'
      simp only [HotMem, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2,
        emp_sepConj]
      simp only [hS', hB']
      xsep hm'
    · show 5 * ph + pl k (512 + 32 * (f - 1)) < n
      simp only [ph, pl]
      simp only [ph, pl] at hn
      omega
  have hcond : BitVec.setWidth 32 s.regs.r11.toBitVec = 1#32 := by assumption
  have hfe : f = 1 := by
    have h2 : (BitVec.setWidth 32 s.regs.r11.toBitVec).toNat = 1 := by rw [hcond]; rfl
    rw [BitVec.toNat_setWidth, h11] at h2
    omega
  rw [hfe] at hmod
  have hmod0 : Goal (KView.withEnv W) x = (aUW x.fe k a >>= PK md inn) x.σ := by
    refine uw_done_of_run hmod ?_
    rw [uw_fuel0]; exact pure_run a
  refine exit_outer (C := cuts W nd x t R ra) (.uwDone a k inn md φc) rfl
    (fun m' hm' => ⟨?_, ?_, ?_⟩)
  · exact ⟨hhot, hsia, h10, hk32, hla, h8, h9, hmod0⟩
  · show SepProp.Satisfies (HotMem W x R ra t φc) m'
    simp only [HotMem, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2,
      emp_sepConj]
    simp only [hS', hB']
    xsep hm'
  · show 5 * ph + pl k 256 < n
    simp only [ph, pl]
    simp only [ph, pl] at hn
    omega

/-- **`prop_pw__uw_j`**: the walk down the spine to the argument the step takes. `rdi` follows the function
child (unit `cur+1`) and `rax` counts the steps left. -/
theorem r_i_j {kk : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.PropPw.code kk) (nd : Nat)
    (x : KArgs (KView.withEnv W) HE) (R : SepProp) (ra : Int64) (t : MachineData)
    (ee : Handle) (f k : Nat) (inn : Option (List Handle × Handle)) (md : Mode) (n : Nat)
    (cur : Handle) (acc args : List Handle) (i jj : Nat) (φc : Nat) :
    (icuts W nd x t R ra ee f k inn md).Region
      ((cuts W nd x t R ra).Tgt ((propPwC W nd).Outcome 0 x R ra t) n) (.jw cur acc args i jj φc) := by
  xenter hk
  obtain ⟨⟨hhot, hsi, h10, hk32, h11, hf1, hf4, hlee, h8, h9⟩, hdi, hax, hi1, hlen, ⟨mm, hmm, him⟩,
    hargs, hmod⟩ := hpre
  obtain ⟨hsp, hdf, hkept, hsaved, h14, h15, hal, hneed, harea, hlim, hφt, hrep, hacc, hφc⟩ := hhot
  have hhot : Hot W nd x t φc s :=
    ⟨hsp, hdf, hkept, hsaved, h14, h15, hal, hneed, harea, hlim, hφt, hrep, hacc, hφc⟩
  have hB' : x.B = s.regs.r15.toBitVec := by rw [hsaved.2.2.2.2.2, h15]
  have hS' : x.S = s.regs.r14.toBitVec := by rw [hsaved.2.2.2.2.1, h14]
  have hB : RdOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := by
    rw [← hB']; exact RdOK.of_wr hacc.1.2.1
  obtain hc | ⟨fnc, ac, hvc, hfnc, -, hmc⟩ := ConLecheX86.Prove.F5.Spine.numArgsS_cases hmm
  · obtain ⟨v, -, -, hm0⟩ := hc
    omega
  obtain ⟨-, hfl, -, -, hc32⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hrep.1 hvc
  have hfl' : x.x.img.us.getD (cur + 1) 0 = BitVec.ofNat 32 fnc ∧
      x.x.img.us.getD (cur + 2) 0 = BitVec.ofNat 32 ac := hfl
  have hspan : cur + 3 ≤ x.x.img.us.length := viewE_span hrep.1 hvc
  have hfnc32 : fnc < 2 ^ 32 := by (try simp only [handle_eq] at hfnc hc32 ⊢); omega
  have hdlt : s.regs.rdi.toBitVec.toNat < x.x.img.us.length := by
    (try simp only [handle_eq] at hdi hspan ⊢); omega
  have hdlt1 : s.regs.rdi.toBitVec.toNat + 1 < x.x.img.us.length := by
    (try simp only [handle_eq] at hdi hspan ⊢); omega
  have hdifn : (BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat = fnc :=
    ldU hdi hfl'.1 hfnc32
  have hax1 : (s.regs.rax.toBitVec - 1#64).toNat = i - 1 :=
    ConLecheX86.Prove.F5.Spine.sub1_toNat hax hi1
  have hargs' : Red.appArgsAccS x.σ.store fnc (ac :: acc) = some args := by
    rwa [ConLecheX86.Prove.F5.Spine.appArgsAccS_app hvc hfnc] at hargs
  try simp only [handle_eq] at hdi
  simp only [HotMem, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
  simp only [hS', hB']
  xrunH hk stops ["prop_pw__uw", "prop_pw__uw_done"]
  case ht =>
    have hcond : (s.regs.rax.toBitVec == 1#64) = false := by assumption
    have hine : i ≠ 1 := by
      intro he
      rw [he] at hax
      have he1 : s.regs.rax.toBitVec = 1#64 := BitVec.eq_of_toNat_eq (by rw [hax]; rfl)
      rw [he1] at hcond
      simp at hcond
    xcut (.jw fnc (ac :: acc) args (i - 1) jj φc)
    · exact ⟨⟨hhot, hsi, h10, hk32, h11, hf1, hf4, hlee, h8, h9⟩, hdifn, hax1, by omega,
        by simp only [List.length_cons]; omega, ⟨mm - 1, hmc, by omega⟩, hargs', hmod⟩
    · simp only [HotMem, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2,
        emp_sepConj]
      simp only [hS', hB']
      xsep hm
    · omega
  have hcond : s.regs.rax.toBitVec = 1#64 := by assumption
  have hi1' : i = 1 := by
    have h2 : s.regs.rax.toBitVec.toNat = 1 := by simp [hcond]
    omega
  obtain hc2 | ⟨fn2, a2, hv2, hf2, -, -⟩ := ConLecheX86.Prove.F5.Spine.numArgsS_cases hmc
  · obtain ⟨v2, -, -, hm0⟩ := hc2
    omega
  have hpick : args.getD (args.length - 1 - jj) ee = a2 :=
    args_pick hargs' (by simp only [List.length_cons]; omega) hv2 hf2
  rw [hpick] at hmod
  xcut (.take fnc fn2 a2 φc)
  · exact ⟨⟨hhot, hsi, h10, hk32, h11, hf1, hf4, hlee, h8, h9⟩, hdifn, hv2, hmod⟩
  · simp only [HotMem, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2,
      emp_sepConj]
    simp only [hS', hB']
    xsep hm
  · omega

/-- **`prop_pw__uw_app`**: the spine walk. `rdi` follows the function child (unit `cur+1`) and `rcx` counts
the application nodes passed; at the head of the spine it falls into `prop_pw__uw_hd`. -/
theorem r_i_app {kc : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.PropPw.code kc) (nd : Nat)
    (x : KArgs (KView.withEnv W) HE) (R : SepProp) (ra : Int64) (t : MachineData)
    (ee : Handle) (f k : Nat) (inn : Option (List Handle × Handle)) (md : Mode) (n : Nat)
    (cur : Handle) (c : Nat) (φc : Nat) :
    (icuts W nd x t R ra ee f k inn md).Region
      ((cuts W nd x t R ra).Tgt ((propPwC W nd).Outcome 0 x R ra t) n) (.app cur c φc) := by
  xenter hk
  obtain ⟨⟨hhot, hsi, h10, hk32, h11, hf1, hf4, hlee, h8, h9⟩, hdi, ⟨fn, aa, hvc⟩, hcx, hcc, hfneq,
    hnum, hmod⟩ := hpre
  obtain ⟨hsp, hdf, hkept, hsaved, h14, h15, hal, hneed, harea, hlim, hφt, hrep, hacc, hφc⟩ := hhot
  have hhot : Hot W nd x t φc s :=
    ⟨hsp, hdf, hkept, hsaved, h14, h15, hal, hneed, harea, hlim, hφt, hrep, hacc, hφc⟩
  have hkeep : IKeep W nd x t φc ee f k inn md s :=
    ⟨hhot, hsi, h10, hk32, h11, hf1, hf4, hlee, h8, h9⟩
  have hB' : x.B = s.regs.r15.toBitVec := by rw [hsaved.2.2.2.2.2, h15]
  have hS' : x.S = s.regs.r14.toBitVec := by rw [hsaved.2.2.2.2.1, h14]
  have hB : RdOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := by
    rw [← hB']; exact RdOK.of_wr hacc.1.2.1
  obtain ⟨-, hfl, -, -, hc32⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hrep.1 hvc
  obtain ⟨hfnc, hac, hlfn, hlaa⟩ := ConLecheX86.Prove.F5.Spine.app_kids hrep.1.wf hvc
  have hfl' : x.x.img.us.getD (cur + 1) 0 = BitVec.ofNat 32 fn ∧
      x.x.img.us.getD (cur + 2) 0 = BitVec.ofNat 32 aa := hfl
  have hfn32 : fn < 2 ^ 32 := by (try simp only [handle_eq] at hfnc hc32 ⊢); omega
  have hspan : cur + 3 ≤ x.x.img.us.length := viewE_span hrep.1 hvc
  obtain ⟨vb, hvb⟩ := Option.isSome_iff_exists.mp hlfn
  have hspanb : fn + 3 ≤ x.x.img.us.length := viewE_span hrep.1 hvb
  have hdlt : s.regs.rdi.toBitVec.toNat < x.x.img.us.length := by
    (try simp only [handle_eq] at hdi hspan ⊢); omega
  have hdlt1 : s.regs.rdi.toBitVec.toNat + 1 < x.x.img.us.length := by
    (try simp only [handle_eq] at hdi hspan ⊢); omega
  have hdifn : (BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat = fn :=
    ldU hdi hfl'.1 hfn32
  have hfnlt : (BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat
      < x.x.img.us.length := by
    rw [hdifn]; (try simp only [handle_eq] at hspanb ⊢); omega
  have hcx1 : (s.regs.rcx.toBitVec + 1#64).toNat = c + 1 := by
    have h2 : s.regs.rcx.toBitVec.toNat = c := hcx
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hfneq' : Red.appFnS x.σ.store ee = Red.appFnS x.σ.store fn := by
    rw [hfneq, ConLecheX86.Prove.F5.Spine.appFnS_app hvc hfnc]
  have hnum' : Red.numArgsS x.σ.store ee 0 = (Red.numArgsS x.σ.store fn 0).map (· + (c + 1)) := by
    rw [hnum, ConLecheX86.Prove.F5.Spine.numArgsS_app hvc hfnc,
      ConLecheX86.Prove.F5.Spine.numArgsS_shift, Option.map_map]
    congr 1
    funext y
    simp only [Function.comp_def]
    omega
  simp only [HotMem, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
  simp only [hS', hB']
  xrunH hk stops ["prop_pw__uw", "prop_pw__uw_done"]
  case ht =>
    have heq : BitVec.setWidth 32 (BitVec.setWidth 8 (x.x.img.us.getD
        (BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat 0#32)) = 5#32 := by
      assumption
    rw [hdifn] at heq
    have hte := tag_of hrep.1.arena hvb (by decide) heq
    obtain ⟨fn', aa', rfl⟩ := (ConLecheX86.Prove.F5.Spine.tag_app_iff vb).mp hte
    xcut (.app fn (c + 1) φc)
    · exact ⟨hkeep, hdifn, ⟨fn', aa', hvb⟩, hcx1,
        by (try simp only [handle_eq] at hfnc hcc ⊢); omega, hfneq', hnum', hmod⟩
    · simp only [HotMem, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2,
        emp_sepConj]
      simp only [hS', hB']
      xsep hm
    · (try simp only [handle_eq] at hfnc)
      omega
  have hne5 : (BitVec.setWidth 32 (BitVec.setWidth 8 (x.x.img.us.getD
      (BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat 0#32)) == 5#32)
      = false := by
    assumption
  rw [hdifn] at hne5
  have hteb := tag_ne hrep.1.arena hvb hne5
  have hna : ∀ p q, vb ≠ .app p q := by
    rintro p q rfl
    exact hteb (by simp [tagOf])
  have hnum0 : Red.numArgsS x.σ.store fn 0 = some 0 :=
    ConLecheX86.Prove.F5.Spine.numArgsS_other hvb hna 0
  have hnumee : Red.numArgsS x.σ.store ee 0 = some (c + 1) := by
    rw [hnum', hnum0]; simp
  obtain ⟨args, hargs, hlen⟩ := args_of_num hnumee
  xcut (.hd fn vb args φc)
  · refine ⟨hkeep, hdifn, ?_, hvb, ?_, hargs, ?_, hmod⟩
    · rw [hfneq', ConLecheX86.Prove.F5.Spine.appFnS_other hvb hna]
    · rw [sw32, hdifn]
      exact tag_val hrep.1.arena hvb
    · rw [hlen]; exact hcx1
  · simp only [HotMem, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2,
      emp_sepConj]
    simp only [hS', hB']
    xsep hm
  · simp only [iph]
    omega

set_option maxHeartbeats 1000000 in
theorem r_i_hd {kc : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.PropPw.code kc) (nd : Nat)
    (x : KArgs (KView.withEnv W) HE) (R : SepProp) (ra : Int64) (t : MachineData)
    (ee : Handle) (f k : Nat) (inn : Option (List Handle × Handle)) (md : Mode) (n : Nat)
    (hn : 5 * ph + pl k (512 + 32 * f) ≤ n)
    (hdh : Handle) (v : NodeE) (args : List Handle) (φc : Nat) :
    (icuts W nd x t R ra ee f k inn md).Region
      ((cuts W nd x t R ra).Tgt ((propPwC W nd).Outcome 0 x R ra t) n) (.hd hdh v args φc) := by
  xenter hk
  obtain ⟨⟨hhot, hsi, h10, hk32, h11, hf1, hf4, hlee, h8, h9⟩, hdi, hfn, hv, htag, hargs, hcx,
    hgoal⟩ := hpre
  obtain ⟨hsp, hdf, hkept, hsaved, h14, h15, hal, hneed, harea, hlim, hφt, hrep, hacc, hφc⟩ := hhot
  have hhot : Hot W nd x t φc s :=
    ⟨hsp, hdf, hkept, hsaved, h14, h15, hal, hneed, harea, hlim, hφt, hrep, hacc, hφc⟩
  have hkeep : IKeep W nd x t φc ee f k inn md s :=
    ⟨hhot, hsi, h10, hk32, h11, hf1, hf4, hlee, h8, h9⟩
  have hB' : x.B = s.regs.r15.toBitVec := by rw [hsaved.2.2.2.2.2, h15]
  have hS' : x.S = s.regs.r14.toBitVec := by rw [hsaved.2.2.2.2.1, h14]
  have hB : RdOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := by
    rw [← hB']; exact RdOK.of_wr hacc.1.2.1
  have hEB : RdOK (s.regs.r14.toBitVec + BitVec.ofNat 64 1248) 8 := by
    rw [← hS']; exact RdOK.of_wr (hacc.1.1.sub 1248 8 (by omega))
  have hL : x.x.img.us.length ≤ 2 ^ 32 := by rw [hrep.1.arena.len]; exact hrep.1.wf2.cap_le
  have hstop : ∀ (s' : MachineData), Hot W nd x t φc s' → s'.regs.rsi = s.regs.rsi →
      s'.regs.r10 = s.regs.r10 → s'.regs.r8 = s.regs.r8 → s'.regs.r9 = s.regs.r9 →
      Goal (KView.withEnv W) x = (aUW x.fe k ee >>= PK md inn) x.σ →
      PreUwDone W nd x t φc ee k inn md s' := by
    intro s' hh e1 e2 e3 e4 hu
    exact ⟨hh, by rw [e1]; exact hsi, by rw [e2]; exact h10, hk32, hlee, by rw [e3]; exact h8,
      by rw [e4]; exact h9, hu⟩
  have hspan : hdh + 3 ≤ x.x.img.us.length := viewE_span hrep.1 hv
  obtain ⟨-, -, -, -, hh32⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hrep.1 hv
  have hdlt : s.regs.rdi.toBitVec.toNat < x.x.img.us.length := by
    (try simp only [handle_eq] at hdi hspan ⊢); omega
  have hdlt2 : s.regs.rdi.toBitVec.toNat + 2 < x.x.img.us.length := by
    (try simp only [handle_eq] at hdi hspan ⊢); omega
  simp only [HotMem, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2,
    SepProp.emp_sepConj]
  simp only [hS', hB']
  rw [show (KView.withEnv W).envCells s.regs.r14.toBitVec s.regs.r15.toBitVec x.x.env
      = EnvCells s.regs.r14.toBitVec x.x.env from rfl]
  simp only [EnvCells]
  xrunH hk stops ["prop_pw__uw", "prop_pw__uw_done", "prop_pw__uw_slow", "prop_pw__uw_found"]
  case ht =>
    have hne4 : (BitVec.setWidth 32 s.regs.rax.toBitVec == 4#32) = false := by assumption
    refine exit_outer (C := cuts W nd x t R ra) (.uwDone ee k inn md φc) rfl
      (fun m' hm' => ⟨?_, ?_, ?_⟩)
    · exact hstop _ hhot rfl rfl rfl rfl
        (uw_done_nconst hf1 hgoal hfn hv (tag_ne_of_rax htag hne4))
    · show SepProp.Satisfies (HotMem W x R ra t φc) m'
      simp only [HotMem, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2,
        emp_sepConj]
      simp only [hS', hB']
      rw [show (KView.withEnv W).envCells s.regs.r14.toBitVec s.regs.r15.toBitVec x.x.env
          = EnvCells s.regs.r14.toBitVec x.x.env from rfl]
      simp only [EnvCells]
      xsep hm'
    · show 5 * ph + pl k 256 < n
      simp only [ph, pl]
      simp only [ph, pl] at hn
      omega
  have heq4 : BitVec.setWidth 32 s.regs.rax.toBitVec = 4#32 := by assumption
  obtain ⟨cc, us, rfl⟩ : ∃ cc us, v = .const cc us := by
    have hte : tagOf (.e v) = 4 := tag_eq_of_rax htag (by decide) heq4
    cases v <;> simp [tagOf] at hte <;> exact ⟨_, _, rfl⟩
  have hname : (BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat = cc :=
    name_of_const hrep.1 hdi hv
  obtain ⟨vn, hTv⟩ := const_name_node hrep.1.wf hv
  have hnwlt : cc + 5 < x.x.img.us.length := ConLecheX86.F2.Prove.Env.name_word_lt hrep.1 hTv
  have hcc32 : cc < 2 ^ 32 := by (try simp only [handle_eq] at hnwlt ⊢); omega
  rw [show BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32) = BitVec.ofNat 64 cc from
    BitVec.eq_of_toNat_eq (by rw [hname, BitVec.toNat_ofNat]; omega)]
  have hccN : (BitVec.ofNat 64 cc).toNat = cc := ConLecheX86.Prove.Env.TblWord.ofNat_toNat32 hcc32
  have hnwb : (BitVec.ofNat 64 cc).toNat + 4 < x.x.img.us.length := by
    rw [hccN]; (try simp only [handle_eq] at hnwlt ⊢); omega
  have hnwl : ConLecheX86.F2.Prove.Env.nw x.x.img.us cc < 2 ^ 32 :=
    ConLecheX86.F2.Prove.Env.TblWord.nw_ltU _ _
  have hccA : (BitVec.ofNat 64 cc).toNat = cc ∧ True := ⟨hccN, trivial⟩
  clear hccN hname
  xrunH hk stops ["prop_pw__uw", "prop_pw__uw_done", "prop_pw__uw_slow", "prop_pw__uw_found"]
  case ht =>
    have hccN := hccA.1
    xcut (.slw hdh cc us args φc)
    · exact ⟨hkeep, hccN, ⟨vn, hTv⟩, hfn, hv, hargs, hcx, hgoal⟩
    · simp only [HotMem, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2,
        emp_sepConj]
      simp only [hS', hB']
      rw [show (KView.withEnv W).envCells s.regs.r14.toBitVec s.regs.r15.toBitVec x.x.env
          = EnvCells s.regs.r14.toBitVec x.x.env from rfl]
      simp only [EnvCells]
      xsep hm
    · simp only [iph]
      omega
  have hnz : (x.x.img.us.getD ((BitVec.ofNat 64 cc).toNat + 4) 0#32 == 0#32) = false := by assumption
  have hccN := hccA.1
  rw [hccN] at hnz
  have hne : ConLecheX86.F2.Prove.Env.nw x.x.img.us cc ≠ 0 := by
    rw [ConLecheX86.F2.Prove.Env.TblWord.nw_eqU]
    exact ConLecheX86.F2.Prove.Env.TblWord.u32_neU hnz
  obtain ⟨kk', cst, hc, hoff, hfind, -, -⟩ :=
    ConLecheX86.F2.Prove.Env.findTableV_of_nw hrep.2.2.1.1 hTv rfl hne
  have hcrec := hrep.2.2.1.1.crec kk' cst _ hc hoff
  xcut (.fnd hdh cc us cst args φc)
  · refine ⟨hkeep, hfn, hv, hfind,
      ⟨ConLecheX86.F2.Prove.Env.nw x.x.img.us cc, Or.inl ⟨?_, rfl, hcrec⟩⟩, hargs, hcx, hgoal⟩
    rw [hccN, ConLecheX86.F2.Prove.Env.TblWord.sw_nwU, ConLecheX86.Prove.Env.TblWord.mul8]
  · simp only [HotMem, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2,
      emp_sepConj]
    simp only [hS', hB']
    rw [show (KView.withEnv W).envCells s.regs.r14.toBitVec s.regs.r15.toBitVec x.x.env
        = EnvCells s.regs.r14.toBitVec x.x.env from rfl]
    simp only [EnvCells]
    xsep hm
  · simp only [iph]
    omega

set_option maxHeartbeats 1000000 in
theorem r_i_fnd {kc : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.PropPw.code kc) (nd : Nat)
    (x : KArgs (KView.withEnv W) HE) (R : SepProp) (ra : Int64) (t : MachineData)
    (ee : Handle) (f k : Nat) (inn : Option (List Handle × Handle)) (md : Mode) (n : Nat)
    (hn : 5 * ph + pl k (512 + 32 * f) ≤ n)
    (hd c us : Handle) (cst : CInfoH) (args : List Handle) (φc : Nat) :
    (icuts W nd x t R ra ee f k inn md).Region
      ((cuts W nd x t R ra).Tgt ((propPwC W nd).Outcome 0 x R ra t) n) (.fnd hd c us cst args φc) := by
  xenter hk
  obtain ⟨⟨hhot, hsi, h10, hk32, h11, hf1, hf4, hlee, h8, h9⟩, hfn, hvc, hfind, hrec, hargs, hcx,
    hgoal⟩ := hpre
  obtain ⟨hsp, hdf, hkept, hsaved, h14, h15, hal, hneed, harea, hlim, hφt, hrep, hacc, hφc⟩ := hhot
  have hhot : Hot W nd x t φc s :=
    ⟨hsp, hdf, hkept, hsaved, h14, h15, hal, hneed, harea, hlim, hφt, hrep, hacc, hφc⟩
  have hkeep : IKeep W nd x t φc ee f k inn md s :=
    ⟨hhot, hsi, h10, hk32, h11, hf1, hf4, hlee, h8, h9⟩
  have hB' : x.B = s.regs.r15.toBitVec := by rw [hsaved.2.2.2.2.2, h15]
  have hS' : x.S = s.regs.r14.toBitVec := by rw [hsaved.2.2.2.2.1, h14]
  have hB : RdOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := by
    rw [← hB']; exact RdOK.of_wr hacc.1.2.1
  have hee32 : ee < 2 ^ 32 := hlee.lt32 hrep.1.wf
  obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
  have hstop : ∀ (s' : MachineData), Hot W nd x t φc s' → s'.regs.rsi = s.regs.rsi →
      s'.regs.r10 = s.regs.r10 → s'.regs.r8 = s.regs.r8 → s'.regs.r9 = s.regs.r9 →
      unwrapIdDefsH x.fe (f' + 1) ee x.σ = .ok (ee, x.σ) →
      PreUwDone W nd x t φc ee k inn md s' := by
    intro s' hh e1 e2 e3 e4 hu
    exact ⟨hh, by rw [e1]; exact hsi, by rw [e2]; exact h10, hk32, hlee, by rw [e3]; exact h8,
      by rw [e4]; exact h9, uw_done_of_run hgoal hu⟩
  simp only [HotMem, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2,
    SepProp.emp_sepConj]
  simp only [hS', hB']
  rw [show (KView.withEnv W).envCells s.regs.r14.toBitVec s.regs.r15.toBitVec x.x.env
      = EnvCells s.regs.r14.toBitVec x.x.env from rfl]
  obtain ⟨o, hcase⟩ := hrec
  rcases hcase with ⟨hrax, hrdx, hcrec⟩ | ⟨hrax, hrdx, hcrec⟩
  ·
    obtain ⟨hetle, hwE, hgE, -⟩ := Uw6.envWords hrep.2.2.1.1 hacc.2.2.1
    have hpos : 0 < x.x.env.eb.toNat := hrep.2.2.1.1.eb_geom.1
    have hwE' : WrOK x.x.env.eb (8 * x.x.env.ews.length) := hwE
    have ho6 : o + 6 ≤ x.x.env.et := hcrec.1
    have hkind : ConLecheX86.Prove.Store.fld (x.x.env.ews.getD o 0#64) 0 8 = ckOf cst := hcrec.kind
    have hk256 : ConLecheX86.Prove.Store.fld (x.x.env.ews.getD o 0#64) 0 8 < 256 := by
      simp only [ConLecheX86.Prove.Store.fld]; omega
    have hrd0 : RdOK (s.regs.rax.toBitVec + BitVec.ofNat 64 0) 1 :=
      rdokFld hwE' hrax (by omega) (by omega)
    have hrd20 : RdOK (s.regs.rax.toBitVec + BitVec.ofNat 64 20) 4 :=
      rdokFld hwE' hrax (by omega) (by omega)
    rw [BitVec.add_zero] at hrd0
    refine wpSRd (rdFld (j := 0) (b := 0) (c := 0) (w := .W8)
      (Uw6.envWordsAt (S := s.regs.r14.toBitVec) (by xent) hrep.2.2.1.1 hacc.2.2.1) hrax rfl
      (by decide) (by omega)) (fun hrk => ?_)
    refine wpSRd (rdFld (j := 2) (b := 4) (c := 20) (w := .W32)
      (Uw6.envWordsAt (S := s.regs.r14.toBitVec) (by xent) hrep.2.2.1.1 hacc.2.2.1) hrax rfl
      (by decide) (by omega)) (fun hrv => ?_)
    rw [BitVec.add_zero] at hrk
    xrunH hk stops ["prop_pw__uw", "prop_pw__uw_done", "prop_pw__uw_lpe"]
    case ht =>
      have hne : (BitVec.ofNat 8 (ConLecheX86.Prove.Store.fld (x.x.env.ews.getD o 0#64) 0 8) == 2#8)
          = false := by
        assumption
      have hck : ckOf cst ≠ 2 := by
        rw [← hkind]; exact ofNat8_ne hk256 (by decide) hne
      have hnd : ∀ cv vv hint, x.fe.findV x.σ.store c ≠ some (.defnInfo cv vv hint) := by
        intro cv vv hint hh
        rw [hfind, Option.some.injEq] at hh
        subst hh
        exact hck rfl
      refine exit_outer (C := cuts W nd x t R ra) (.uwDone ee k inn md φc) rfl
        (fun m' hm' => ⟨?_, ?_, ?_⟩)
      · exact hstop _ hhot rfl rfl rfl rfl (uw_ndefn hfn hvc hnd)
      · show SepProp.Satisfies (HotMem W x R ra t φc) m'
        simp only [HotMem, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell,
          StoreCells2, emp_sepConj]
        simp only [hS', hB']
        rw [show (KView.withEnv W).envCells s.regs.r14.toBitVec s.regs.r15.toBitVec x.x.env
            = EnvCells s.regs.r14.toBitVec x.x.env from rfl]
        xsep hm'
      · show 5 * ph + pl k 256 < n
        simp only [ph, pl]
        simp only [ph, pl] at hn
        omega
    have hk2 : BitVec.ofNat 8 (ConLecheX86.Prove.Store.fld (x.x.env.ews.getD o 0#64) 0 8) = 2#8 := by
      assumption
    obtain ⟨cv, vv, hint, rfl⟩ : ∃ cv vv hint, cst = .defnInfo cv vv hint :=
      ckOf_eq_defn.mp (by rw [← hkind]; exact ofNat8_val hk256 (by decide) hk2)
    have hval : ConLecheX86.Prove.Store.fld (x.x.env.ews.getD (o + 2) 0#64) 32 32 = vv :=
      hcrec.2.2.2.2.2.1
    have hlvv : LiveE x.σ.store vv := FoundDecs.val_live hrep.2.2.1.decs hfind rfl
    obtain ⟨vnode, hvnode⟩ := Option.isSome_iff_exists.mp hlvv
    have hvv32 : vv < 2 ^ 32 := hlvv.lt32 hrep.1.wf
    have hspanvv : vv + 3 ≤ x.x.img.us.length := viewE_span hrep.1 hvnode
    have hvvn : (BitVec.setWidth 64 (BitVec.ofNat 32
        (ConLecheX86.Prove.Store.fld (x.x.env.ews.getD (o + 2) 0#64) 32 32))).toNat = vv := by
      rw [zxOfNat32 (by simp only [ConLecheX86.Prove.Store.fld]; omega)]
      exact hval
    have hdlt : (BitVec.setWidth 64 (BitVec.ofNat 32
        (ConLecheX86.Prove.Store.fld (x.x.env.ews.getD (o + 2) 0#64) 32 32))).toNat
        < x.x.img.us.length := by
      (try simp only [handle_eq] at hvvn hspanvv ⊢); omega
    have hfindd : IFind W x ee vv args := ⟨hd, c, us, cv, hint, hfn, hvc, hfind, hargs⟩
    have hvvnA : (BitVec.setWidth 64 (BitVec.ofNat 32
        (ConLecheX86.Prove.Store.fld (x.x.env.ews.getD (o + 2) 0#64) 32 32))).toNat = vv ∧ True :=
      ⟨hvvn, trivial⟩
    clear hvvn hval hkind hrk hrv
    xrunH hk stops ["prop_pw__uw", "prop_pw__uw_done", "prop_pw__uw_lpe"]
    case ht =>
      have hne6 : (BitVec.setWidth 32 (BitVec.setWidth 8 (x.x.img.us.getD
          (BitVec.setWidth 64 (BitVec.ofNat 32
            (ConLecheX86.Prove.Store.fld (x.x.env.ews.getD (o + 2) 0#64) 32 32))).toNat 0#32)) == 6#32)
          = false := by
        assumption
      have hvvn := hvvnA.1
      rw [hvvn] at hne6
      have hteb := tag_ne hrep.1.arena hvnode hne6
      have hnlam : ∀ tt bb, vnode ≠ .lam tt bb := by
        rintro tt bb rfl
        exact hteb (by simp [tagOf])
      xcut (.lpe vv args vv vnode 0 φc)
      · refine ⟨hkeep, hfindd, hvvn, hvnode, hnlam, ?_, rfl, hcx,
          by (try simp only [handle_eq] at hvv32 ⊢); omega, rfl, hgoal⟩
        rw [sw32, hvvn]
        exact tag_val hrep.1.arena hvnode
      · simp only [HotMem, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell,
          StoreCells2, emp_sepConj]
        simp only [hS', hB']
        rw [show (KView.withEnv W).envCells s.regs.r14.toBitVec s.regs.r15.toBitVec x.x.env
            = EnvCells s.regs.r14.toBitVec x.x.env from rfl]
        xsep hm
      · simp only [iph]
        omega
    have heq : BitVec.setWidth 32 (BitVec.setWidth 8 (x.x.img.us.getD
        (BitVec.setWidth 64 (BitVec.ofNat 32
          (ConLecheX86.Prove.Store.fld (x.x.env.ews.getD (o + 2) 0#64) 32 32))).toNat 0#32)) = 6#32 := by
      assumption
    have hvvn := hvvnA.1
    rw [hvvn] at heq
    have hte := tag_of hrep.1.arena hvnode (by decide) heq
    obtain ⟨tt, bb, rfl⟩ : ∃ tt bb, vnode = .lam tt bb := by
      cases vnode <;> simp [tagOf] at hte <;> exact ⟨_, _, rfl⟩
    xcut (.lp vv args vv 0 φc)
    · exact ⟨hkeep, hfindd, hvvn, ⟨tt, bb, hvnode⟩, rfl, hcx,
        by (try simp only [handle_eq] at hvv32 ⊢); omega, rfl, hgoal⟩
    · simp only [HotMem, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell,
        StoreCells2, emp_sepConj]
      simp only [hS', hB']
      rw [show (KView.withEnv W).envCells s.regs.r14.toBitVec s.regs.r15.toBitVec x.x.env
          = EnvCells s.regs.r14.toBitVec x.x.env from rfl]
      xsep hm
    · simp only [iph]
      (try simp only [handle_eq] at hvv32 ⊢)
      omega

  ·
    obtain ⟨hetle, hwE, hgE, -⟩ := Uw6.rWords hrep.2.2.1.1 hacc.2.2.1
    have hwE' : WrOK x.x.env.rb (8 * x.x.env.rws.length) := hwE
    have ho6 : o + 6 ≤ x.x.env.rt := hcrec.1
    have hkind : ConLecheX86.Prove.Store.fld (x.x.env.rws.getD o 0#64) 0 8 = ckOf cst := hcrec.kind
    have hk256 : ConLecheX86.Prove.Store.fld (x.x.env.rws.getD o 0#64) 0 8 < 256 := by
      simp only [ConLecheX86.Prove.Store.fld]; omega
    have hrd0 : RdOK (s.regs.rax.toBitVec + BitVec.ofNat 64 0) 1 :=
      rdokFld hwE' hrax (by omega) (by omega)
    have hrd20 : RdOK (s.regs.rax.toBitVec + BitVec.ofNat 64 20) 4 :=
      rdokFld hwE' hrax (by omega) (by omega)
    rw [BitVec.add_zero] at hrd0
    refine wpSRd (rdFld (j := 0) (b := 0) (c := 0) (w := .W8)
      (Uw6.rWordsAt (S := s.regs.r14.toBitVec) (by xent) hrep.2.2.1.1 hacc.2.2.1) hrax rfl
      (by decide) (by omega)) (fun hrk => ?_)
    refine wpSRd (rdFld (j := 2) (b := 4) (c := 20) (w := .W32)
      (Uw6.rWordsAt (S := s.regs.r14.toBitVec) (by xent) hrep.2.2.1.1 hacc.2.2.1) hrax rfl
      (by decide) (by omega)) (fun hrv => ?_)
    rw [BitVec.add_zero] at hrk
    xrunH hk stops ["prop_pw__uw", "prop_pw__uw_done", "prop_pw__uw_lpe"]
    case ht =>
      have hne : (BitVec.ofNat 8 (ConLecheX86.Prove.Store.fld (x.x.env.rws.getD o 0#64) 0 8) == 2#8)
          = false := by
        assumption
      have hck : ckOf cst ≠ 2 := by
        rw [← hkind]; exact ofNat8_ne hk256 (by decide) hne
      have hnd : ∀ cv vv hint, x.fe.findV x.σ.store c ≠ some (.defnInfo cv vv hint) := by
        intro cv vv hint hh
        rw [hfind, Option.some.injEq] at hh
        subst hh
        exact hck rfl
      refine exit_outer (C := cuts W nd x t R ra) (.uwDone ee k inn md φc) rfl
        (fun m' hm' => ⟨?_, ?_, ?_⟩)
      · exact hstop _ hhot rfl rfl rfl rfl (uw_ndefn hfn hvc hnd)
      · show SepProp.Satisfies (HotMem W x R ra t φc) m'
        simp only [HotMem, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell,
          StoreCells2, emp_sepConj]
        simp only [hS', hB']
        rw [show (KView.withEnv W).envCells s.regs.r14.toBitVec s.regs.r15.toBitVec x.x.env
            = EnvCells s.regs.r14.toBitVec x.x.env from rfl]
        xsep hm'
      · show 5 * ph + pl k 256 < n
        simp only [ph, pl]
        simp only [ph, pl] at hn
        omega
    have hk2 : BitVec.ofNat 8 (ConLecheX86.Prove.Store.fld (x.x.env.rws.getD o 0#64) 0 8) = 2#8 := by
      assumption
    obtain ⟨cv, vv, hint, rfl⟩ : ∃ cv vv hint, cst = .defnInfo cv vv hint :=
      ckOf_eq_defn.mp (by rw [← hkind]; exact ofNat8_val hk256 (by decide) hk2)
    have hval : ConLecheX86.Prove.Store.fld (x.x.env.rws.getD (o + 2) 0#64) 32 32 = vv :=
      hcrec.2.2.2.2.2.1
    have hlvv : LiveE x.σ.store vv := FoundDecs.val_live hrep.2.2.1.decs hfind rfl
    obtain ⟨vnode, hvnode⟩ := Option.isSome_iff_exists.mp hlvv
    have hvv32 : vv < 2 ^ 32 := hlvv.lt32 hrep.1.wf
    have hspanvv : vv + 3 ≤ x.x.img.us.length := viewE_span hrep.1 hvnode
    have hvvn : (BitVec.setWidth 64 (BitVec.ofNat 32
        (ConLecheX86.Prove.Store.fld (x.x.env.rws.getD (o + 2) 0#64) 32 32))).toNat = vv := by
      rw [zxOfNat32 (by simp only [ConLecheX86.Prove.Store.fld]; omega)]
      exact hval
    have hdlt : (BitVec.setWidth 64 (BitVec.ofNat 32
        (ConLecheX86.Prove.Store.fld (x.x.env.rws.getD (o + 2) 0#64) 32 32))).toNat
        < x.x.img.us.length := by
      (try simp only [handle_eq] at hvvn hspanvv ⊢); omega
    have hfindd : IFind W x ee vv args := ⟨hd, c, us, cv, hint, hfn, hvc, hfind, hargs⟩
    have hvvnA : (BitVec.setWidth 64 (BitVec.ofNat 32
        (ConLecheX86.Prove.Store.fld (x.x.env.rws.getD (o + 2) 0#64) 32 32))).toNat = vv ∧ True :=
      ⟨hvvn, trivial⟩
    clear hvvn hval hkind hrk hrv
    xrunH hk stops ["prop_pw__uw", "prop_pw__uw_done", "prop_pw__uw_lpe"]
    case ht =>
      have hne6 : (BitVec.setWidth 32 (BitVec.setWidth 8 (x.x.img.us.getD
          (BitVec.setWidth 64 (BitVec.ofNat 32
            (ConLecheX86.Prove.Store.fld (x.x.env.rws.getD (o + 2) 0#64) 32 32))).toNat 0#32)) == 6#32)
          = false := by
        assumption
      have hvvn := hvvnA.1
      rw [hvvn] at hne6
      have hteb := tag_ne hrep.1.arena hvnode hne6
      have hnlam : ∀ tt bb, vnode ≠ .lam tt bb := by
        rintro tt bb rfl
        exact hteb (by simp [tagOf])
      xcut (.lpe vv args vv vnode 0 φc)
      · refine ⟨hkeep, hfindd, hvvn, hvnode, hnlam, ?_, rfl, hcx,
          by (try simp only [handle_eq] at hvv32 ⊢); omega, rfl, hgoal⟩
        rw [sw32, hvvn]
        exact tag_val hrep.1.arena hvnode
      · simp only [HotMem, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell,
          StoreCells2, emp_sepConj]
        simp only [hS', hB']
        rw [show (KView.withEnv W).envCells s.regs.r14.toBitVec s.regs.r15.toBitVec x.x.env
            = EnvCells s.regs.r14.toBitVec x.x.env from rfl]
        xsep hm
      · simp only [iph]
        omega
    have heq : BitVec.setWidth 32 (BitVec.setWidth 8 (x.x.img.us.getD
        (BitVec.setWidth 64 (BitVec.ofNat 32
          (ConLecheX86.Prove.Store.fld (x.x.env.rws.getD (o + 2) 0#64) 32 32))).toNat 0#32)) = 6#32 := by
      assumption
    have hvvn := hvvnA.1
    rw [hvvn] at heq
    have hte := tag_of hrep.1.arena hvnode (by decide) heq
    obtain ⟨tt, bb, rfl⟩ : ∃ tt bb, vnode = .lam tt bb := by
      cases vnode <;> simp [tagOf] at hte <;> exact ⟨_, _, rfl⟩
    xcut (.lp vv args vv 0 φc)
    · exact ⟨hkeep, hfindd, hvvn, ⟨tt, bb, hvnode⟩, rfl, hcx,
        by (try simp only [handle_eq] at hvv32 ⊢); omega, rfl, hgoal⟩
    · simp only [HotMem, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell,
        StoreCells2, emp_sepConj]
      simp only [hS', hB']
      rw [show (KView.withEnv W).envCells s.regs.r14.toBitVec s.regs.r15.toBitVec x.x.env
          = EnvCells s.regs.r14.toBitVec x.x.env from rfl]
      xsep hm
    · simp only [iph]
      (try simp only [handle_eq] at hvv32 ⊢)
      omega

theorem r_i_slw {kc : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.PropPw.code kc) (nd : Nat) (hnd : 256 ≤ nd)
    (hef : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (x : KArgs (KView.withEnv W) HE) (R : SepProp) (ra : Int64) (t : MachineData)
    (ee : Handle) (f k : Nat) (inn : Option (List Handle × Handle)) (md : Mode) (n : Nat)
    (hn : 5 * ph + pl k (512 + 32 * f) ≤ n)
    (hd c us : Handle) (args : List Handle) (φc : Nat) :
    (icuts W nd x t R ra ee f k inn md).Region
      ((cuts W nd x t R ra).Tgt ((propPwC W nd).Outcome 0 x R ra t) n) (.slw hd c us args φc) := by
  xenter hk
  obtain ⟨⟨hhot, hsi, h10, hk32, h11, hf1, hf4, hlee, h8, h9⟩, hdi, hnmv, hfn, hv, hargs, hcx,
    hgoal⟩ := hpre
  obtain ⟨hsp, hdf, hkept, hsaved, h14, h15, hal, hneed, harea, hlim, hφt, hrep, hacc, hφc⟩ := hhot
  have h14t : s.regs.r14 = t.regs.r14 := hsaved.2.2.2.2.1
  have h15t : s.regs.r15 = t.regs.r15 := hsaved.2.2.2.2.2
  have h14' : s.regs.r14.toBitVec = x.S := by rw [h14t]; exact h14
  have h15' : s.regs.r15.toBitVec = x.B := by rw [h15t]; exact h15
  have hspN : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat := by rw [hsp]
  have hareas : StackArea x.lo s.regs.rsp.toBitVec := by rw [hsp]; exact harea
  have h56 : x.lo.toNat + 56 ≤ s.regs.rsp.toBitVec.toNat := by omega
  obtain ⟨hsr, hsw⟩ := hareas.guard (slack := 56) h56
  have hr56 : (s.regs.rsp.toBitVec - 56#64).toNat = s.regs.rsp.toBitVec.toNat - 56 := by
    have := s.regs.rsp.toBitVec.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hareac : StackArea x.lo (s.regs.rsp.toBitVec - 56#64 - 8#64) := by
    have := hareas.below (n := 64) (by omega)
    rwa [show s.regs.rsp.toBitVec - BitVec.ofNat 64 64 = s.regs.rsp.toBitVec - 56#64 - 8#64 by
      bv_omega] at this
  have halc : (s.regs.rsp.toBitVec - 56#64).toNat % 16 = 0 := by omega
  have hlo8 : x.lo.toNat + 8 ≤ (s.regs.rsp.toBitVec - 56#64).toNat := by omega
  have hφ64 : φc < 2 ^ 64 := by
    have hft := hφt
    unfold fuelTop at hft
    omega
  simp only [HotMem, SepProp.emp_sepConj]
  rw [← hsp, frame7 h56]
  xrunH hk
  refine wpS_callEnvFind W (F := ?F) (by xtgt) hef x x.x x.σ φc emp c ?hmem h14' h15' hdi hnmv
    hrep hφ64 hacc hareac hlo8 halc hdf ?hret ?hend
  case hmem =>
    simp only [KAt, SepProp.emp_sepConj]
    xent
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (Or.inl (rmC.out_end_of (KView.withEnv W) hg'
      (by rw [callEntry_r14]; exact h14t) (by rw [callEntry_r15]; exact h15t) hkept
      (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb
        (any_absorb hm')))))))))))
  case hret =>
  intro s1 φ1 hφ1 hans hdi1 h91 h101 h111
  have hφ1' : φ1 ≤ x.φ := Nat.le_trans hφ1 hφc
  have hdone1 : ∀ s' : MachineData, s'.regs.rsp = t.regs.rsp → s'.df = false → Kept t s' →
      Kraken.X64.SysV.SavedRegs t s' → s'.regs.rsi = s.regs.rsi → s'.regs.r10 = s.regs.r10 →
      s'.regs.r8 = s.regs.r8 → s'.regs.r9 = s.regs.r9 →
      Goal (KView.withEnv W) x = (aUW x.fe k ee >>= PK md inn) x.σ →
      PreUwDone W nd x t φ1 ee k inn md s' := by
    intro s' e1 e2 e3 e4 e5 e6 e7 e8 hu
    exact ⟨⟨e1, e2, e3, e4, h14, h15, hal, hneed, harea, hlim, hφt, hrep, hacc, hφ1'⟩,
      by rw [e5]; exact hsi, by rw [e6]; exact h10, hk32, hlee, by rw [e7]; exact h8,
      by rw [e8]; exact h9, hu⟩
  simp only [KAt, SepProp.emp_sepConj]
  cases hfc : x.fe.findV x.σ.store c with
  | none =>
    simp only [FindAns, hfc, afterCall] at hans
    xrunH hk stops ["prop_pw__uw_found", "prop_pw__uw_done"]
    case ht =>
      exfalso
      have hnz : (s1.regs.rax.toBitVec == 0#64) = false := by assumption
      rw [hans.1] at hnz
      simp at hnz
    refine exit_outer (C := cuts W nd x t R ra) (.uwDone ee k inn md φ1) rfl ?_
    intro m' hm'
    refine ⟨?_, ?_, ?_⟩
    · refine hdone1 _ (by first | rfl | exact hsp) (by first | rfl | exact hdf) hkept hsaved
        rfl rfl rfl rfl ?_
      exact uw_done_ndefn hf1 hgoal hfn hv (fun cv vv hint h => by rw [hfc] at h; cases h)
    · show SepProp.Satisfies (HotMem W x R ra t φ1) m'
      simp only [HotMem, SepProp.emp_sepConj]
      rw [← hsp, frame7 h56]
      xsep hm'
    · show 5 * ph + pl k 256 < n
      simp only [ph, pl]
      simp only [ph, pl] at hn
      omega
  | some cst =>
    simp only [FindAns, hfc, afterCall] at hans
    have hraz := ConLecheX86.F2.Prove.Env.CRecAt.rax_ne_zero hrep.2.2.1.1 hans
    xrunH hk stops ["prop_pw__uw_found", "prop_pw__uw_done"]
    case ht =>
      xcut (.fnd hd c us cst args φ1)
      · exact ⟨⟨⟨hsp, by first | rfl | exact hdf, hkept, hsaved, h14, h15, hal, hneed, harea, hlim,
          hφt, hrep, hacc, hφ1'⟩, hsi, h10, hk32, h11, hf1, hf4, hlee, h8, h9⟩,
          hfn, hv, hfc, hans, hargs, hcx, hgoal⟩
      · simp only [HotMem, SepProp.emp_sepConj]
        rw [← hsp, frame7 h56]
        xsep hm
      · simp only [iph]
        omega

/-- **`prop_pw__uw_lp`**: the λ walk of `lamProjH?`. `rdi` follows the body of each λ node (unit `cur+2`) and
`rdx` counts them; at a node that is not a λ the walk falls into `prop_pw__uw_lpe` with the tag in `eax`. -/
theorem r_i_lp {kc : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.PropPw.code kc) (nd : Nat)
    (x : KArgs (KView.withEnv W) HE) (R : SepProp) (ra : Int64) (t : MachineData)
    (ee : Handle) (f k : Nat) (inn : Option (List Handle × Handle)) (md : Mode) (n : Nat)
    (vv : Handle) (args : List Handle) (cur : Handle) (kk : Nat) (φc : Nat) :
    (icuts W nd x t R ra ee f k inn md).Region
      ((cuts W nd x t R ra).Tgt ((propPwC W nd).Outcome 0 x R ra t) n) (.lp vv args cur kk φc) := by
  xenter hk
  obtain ⟨⟨hhot, hsi, h10, hk32, h11, hf1, hf4, hlee, h8, h9⟩, hfind, hdi, ⟨tt, bb, hvc⟩, hdx, hcx,
    hkc, hlpinv, hmod⟩ := hpre
  obtain ⟨hsp, hdf, hkept, hsaved, h14, h15, hal, hneed, harea, hlim, hφt, hrep, hacc, hφc⟩ := hhot
  have hhot : Hot W nd x t φc s :=
    ⟨hsp, hdf, hkept, hsaved, h14, h15, hal, hneed, harea, hlim, hφt, hrep, hacc, hφc⟩
  have hkeep : IKeep W nd x t φc ee f k inn md s :=
    ⟨hhot, hsi, h10, hk32, h11, hf1, hf4, hlee, h8, h9⟩
  have hB' : x.B = s.regs.r15.toBitVec := by rw [hsaved.2.2.2.2.2, h15]
  have hS' : x.S = s.regs.r14.toBitVec := by rw [hsaved.2.2.2.2.1, h14]
  have hB : RdOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := by
    rw [← hB']; exact RdOK.of_wr hacc.1.2.1
  obtain ⟨-, hfl, -, -, hc32⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hrep.1 hvc
  obtain ⟨htt, hbbc, hltt, hlbb⟩ := lam_kids hrep.1.wf hvc
  have hfl' : x.x.img.us.getD (cur + 1) 0 = BitVec.ofNat 32 tt ∧
      x.x.img.us.getD (cur + 2) 0 = BitVec.ofNat 32 bb := hfl
  have hbb32 : bb < 2 ^ 32 := by (try simp only [handle_eq] at hbbc hc32 ⊢); omega
  have hspan : cur + 3 ≤ x.x.img.us.length := viewE_span hrep.1 hvc
  obtain ⟨vb, hvb⟩ := Option.isSome_iff_exists.mp hlbb
  have hspanb : bb + 3 ≤ x.x.img.us.length := viewE_span hrep.1 hvb
  have hdlt : s.regs.rdi.toBitVec.toNat < x.x.img.us.length := by
    (try simp only [handle_eq] at hdi hspan ⊢); omega
  have hdlt2 : s.regs.rdi.toBitVec.toNat + 2 < x.x.img.us.length := by
    (try simp only [handle_eq] at hdi hspan ⊢); omega
  have hdibb : (BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat = bb :=
    ldU hdi hfl'.2 hbb32
  have hbblt : (BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat
      < x.x.img.us.length := by
    rw [hdibb]; (try simp only [handle_eq] at hspanb ⊢); omega
  have hdx1 : (s.regs.rdx.toBitVec + 1#64).toNat = kk + 1 := by
    have h2 : s.regs.rdx.toBitVec.toNat = kk := hdx
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hlpinv' : lamProjH? 0 vv x.σ = lamProjH? (kk + 1) bb x.σ := lp_step hlpinv hvc hbbc
  simp only [HotMem, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
  simp only [hS', hB']
  xrunH hk stops ["prop_pw__uw", "prop_pw__uw_done"]
  case ht =>
    have heq : BitVec.setWidth 32 (BitVec.setWidth 8 (x.x.img.us.getD
        (BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat 0#32)) = 6#32 := by
      assumption
    rw [hdibb] at heq
    have hte := tag_of hrep.1.arena hvb (by decide) heq
    obtain ⟨tt', bb', rfl⟩ : ∃ a b, vb = .lam a b := by
      cases vb <;> simp [tagOf] at hte <;> exact ⟨_, _, rfl⟩
    xcut (.lp vv args bb (kk + 1) φc)
    · exact ⟨hkeep, hfind, hdibb, ⟨tt', bb', hvb⟩, hdx1, hcx,
        by (try simp only [handle_eq] at hbbc hkc ⊢); omega, hlpinv', hmod⟩
    · simp only [HotMem, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2,
        emp_sepConj]
      simp only [hS', hB']
      xsep hm
    · (try simp only [handle_eq] at hbbc)
      omega
  have hne6 : (BitVec.setWidth 32 (BitVec.setWidth 8 (x.x.img.us.getD
      (BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat 0#32)) == 6#32)
      = false := by
    assumption
  rw [hdibb] at hne6
  have hteb := tag_ne hrep.1.arena hvb hne6
  xcut (.lpe vv args bb vb (kk + 1) φc)
  · refine ⟨hkeep, hfind, hdibb, hvb, ?_, ?_, hdx1, hcx,
      by (try simp only [handle_eq] at hbbc hkc ⊢); omega, hlpinv', hmod⟩
    · rintro tt' bb' rfl
      exact hteb (by simp [tagOf])
    · rw [sw32, hdibb]
      exact tag_val hrep.1.arena hvb
  · simp only [HotMem, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2,
      emp_sepConj]
    simp only [hS', hB']
    xsep hm
  · simp only [iph]
    omega

/-- **`prop_pw__uw_lpe`, at a node that is not a bound variable**: the tag test takes and the step ends with the
term unchanged (`prop_pw__uw_done`). The fact that the tag is not 1 is handed to the stepper, which drops the
path that falls through (the index load there reads units only a bound variable has). -/
theorem r_i_lpe_nb {kc : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.PropPw.code kc) (nd : Nat)
    (x : KArgs (KView.withEnv W) HE) (R : SepProp) (ra : Int64) (t : MachineData)
    (ee : Handle) (f k : Nat) (inn : Option (List Handle × Handle)) (md : Mode) (n : Nat)
    (hn : 5 * ph + pl k (512 + 32 * f) ≤ n)
    (vv : Handle) (args : List Handle) (cur : Handle) (v : NodeE) (kk : Nat) (φc : Nat)
    (hnb : ∀ jj, v ≠ .bvar jj) :
    (icuts W nd x t R ra ee f k inn md).Region
      ((cuts W nd x t R ra).Tgt ((propPwC W nd).Outcome 0 x R ra t) n) (.lpe vv args cur v kk φc) := by
  xenter hk
  obtain ⟨⟨hhot, hsi, h10, hk32, h11, hf1, hf4, hlee, h8, h9⟩, hfind, hdi, hvc, hnlam, hrax, hdx, hcx,
    hkc, hlpinv, hmod⟩ := hpre
  obtain ⟨hsp, hdf, hkept, hsaved, h14, h15, hal, hneed, harea, hlim, hφt, hrep, hacc, hφc⟩ := hhot
  obtain ⟨hd0, c0, us0, cv0, hint0, hafn, hvhd, hfc, hargs⟩ := hfind
  have hhot : Hot W nd x t φc s :=
    ⟨hsp, hdf, hkept, hsaved, h14, h15, hal, hneed, harea, hlim, hφt, hrep, hacc, hφc⟩
  have hkeep : IKeep W nd x t φc ee f k inn md s :=
    ⟨hhot, hsi, h10, hk32, h11, hf1, hf4, hlee, h8, h9⟩
  have hfind : IFind W x ee vv args := ⟨hd0, c0, us0, cv0, hint0, hafn, hvhd, hfc, hargs⟩
  have hB' : x.B = s.regs.r15.toBitVec := by rw [hsaved.2.2.2.2.2, h15]
  have hS' : x.S = s.regs.r14.toBitVec := by rw [hsaved.2.2.2.2.1, h14]
  have hB : RdOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := by
    rw [← hB']; exact RdOK.of_wr hacc.1.2.1
  have hee32 : ee < 2 ^ 32 := hlee.lt32 hrep.1.wf
  have hnum : Red.numArgsS x.σ.store ee 0 = some args.length := num_of_args hargs
  have hsiee : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rsi.toBitVec)).toNat = ee :=
    zext32 hsi hee32
  obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
  have hstop : ∀ (s' : MachineData), Hot W nd x t φc s' → s'.regs.rsi = s.regs.rsi →
      s'.regs.r10 = s.regs.r10 → s'.regs.r8 = s.regs.r8 → s'.regs.r9 = s.regs.r9 →
      unwrapIdDefsH x.fe (f' + 1) ee x.σ = .ok (ee, x.σ) →
      PreUwDone W nd x t φc ee k inn md s' := by
    intro s' hh e1 e2 e3 e4 hu
    exact ⟨hh, by rw [e1]; exact hsi, by rw [e2]; exact h10, hk32, hlee, by rw [e3]; exact h8,
      by rw [e4]; exact h9, uw_done_of_run hmod hu⟩
  simp only [HotMem, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
  simp only [hS', hB']
  have hne1 : (BitVec.setWidth 32 s.regs.rax.toBitVec == 1#32) = false := by
    rw [hrax]
    cases v with
    | bvar jj => exact absurd rfl (hnb jj)
    | _ => first | rfl | simp [tagOf] | decide
  have hl0 : lamProjH? 0 vv x.σ = .ok (none, x.σ) := hlpinv.trans (lp_other hvc hnlam hnb)
  xrunH hk stops ["prop_pw__uw", "prop_pw__uw_done"]
  case ht =>
    refine exit_outer (C := cuts W nd x t R ra) (.uwDone ee k inn md φc) rfl
      (fun m' hm' => ⟨?_, ?_, ?_⟩)
    · exact hstop _ hhot rfl rfl rfl rfl (uw_nolp hafn hvhd hfc hl0)
    · show SepProp.Satisfies (HotMem W x R ra t φc) m'
      simp only [HotMem, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell,
        StoreCells2, emp_sepConj]
      simp only [hS', hB']
      xsep hm'
    · show 5 * ph + pl k 256 < n
      simp only [ph, pl]
      simp only [ph, pl] at hn
      omega

/-- **`prop_pw__uw_lpe`, at a bound variable `bvar j`**: its index is the 64-bit word at units `cur+2`, `cur+3`
(a bound variable's node has six units). `j` must be below the binder count `kk` and the spine's argument
count must be `kk`, else the step ends (`prop_pw__uw_done`); at `j = 0` the argument wanted is the root's own
(`prop_pw__uw_take`), otherwise the walk `prop_pw__uw_j` goes down to it. -/
theorem r_i_lpe_bv {kc : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.PropPw.code kc) (nd : Nat)
    (x : KArgs (KView.withEnv W) HE) (R : SepProp) (ra : Int64) (t : MachineData)
    (ee : Handle) (f k : Nat) (inn : Option (List Handle × Handle)) (md : Mode) (n : Nat)
    (hn : 5 * ph + pl k (512 + 32 * f) ≤ n)
    (vv : Handle) (args : List Handle) (cur : Handle) (j : Nat) (kk : Nat) (φc : Nat) :
    (icuts W nd x t R ra ee f k inn md).Region
      ((cuts W nd x t R ra).Tgt ((propPwC W nd).Outcome 0 x R ra t) n) (.lpe vv args cur (.bvar j) kk φc) := by
  xenter hk
  obtain ⟨⟨hhot, hsi, h10, hk32, h11, hf1, hf4, hlee, h8, h9⟩, hfind, hdi, hvc, hnlam, hrax, hdx, hcx,
    hkc, hlpinv, hmod⟩ := hpre
  obtain ⟨hsp, hdf, hkept, hsaved, h14, h15, hal, hneed, harea, hlim, hφt, hrep, hacc, hφc⟩ := hhot
  obtain ⟨hd0, c0, us0, cv0, hint0, hafn, hvhd, hfc, hargs⟩ := hfind
  have hhot : Hot W nd x t φc s :=
    ⟨hsp, hdf, hkept, hsaved, h14, h15, hal, hneed, harea, hlim, hφt, hrep, hacc, hφc⟩
  have hkeep : IKeep W nd x t φc ee f k inn md s :=
    ⟨hhot, hsi, h10, hk32, h11, hf1, hf4, hlee, h8, h9⟩
  have hfind : IFind W x ee vv args := ⟨hd0, c0, us0, cv0, hint0, hafn, hvhd, hfc, hargs⟩
  have hB' : x.B = s.regs.r15.toBitVec := by rw [hsaved.2.2.2.2.2, h15]
  have hS' : x.S = s.regs.r14.toBitVec := by rw [hsaved.2.2.2.2.1, h14]
  have hB : RdOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := by
    rw [← hB']; exact RdOK.of_wr hacc.1.2.1
  have hee32 : ee < 2 ^ 32 := hlee.lt32 hrep.1.wf
  have hnum : Red.numArgsS x.σ.store ee 0 = some args.length := num_of_args hargs
  have hsiee : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rsi.toBitVec)).toNat = ee :=
    zext32 hsi hee32
  obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
  have hstop : ∀ (s' : MachineData), Hot W nd x t φc s' → s'.regs.rsi = s.regs.rsi →
      s'.regs.r10 = s.regs.r10 → s'.regs.r8 = s.regs.r8 → s'.regs.r9 = s.regs.r9 →
      unwrapIdDefsH x.fe (f' + 1) ee x.σ = .ok (ee, x.σ) →
      PreUwDone W nd x t φc ee k inn md s' := by
    intro s' hh e1 e2 e3 e4 hu
    exact ⟨hh, by rw [e1]; exact hsi, by rw [e2]; exact h10, hk32, hlee, by rw [e3]; exact h8,
      by rw [e4]; exact h9, uw_done_of_run hmod hu⟩
  simp only [HotMem, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
  simp only [hS', hB']
  have hj16 : j < 2 ^ 16 := bvar_lt hrep.1.wf hvc
  obtain ⟨-, hfl, -, hspan6, -⟩ := live_facts2 hrep.1 hvc
  have hpk : u64At x.x.img.us (cur + 2) = BitVec.ofNat 64 j := hfl
  have hspan6' : cur + 6 ≤ x.x.img.us.length := by
    first
      | simpa [Node.units, Node.small, Node.words] using hspan6
      | exact hspan6
  have hdlt3 : s.regs.rdi.toBitVec.toNat + 2 + 1 < x.x.img.us.length := by
    (try simp only [handle_eq] at hdi hspan6' ⊢); omega
  have hdlt3' : s.regs.rdi.toBitVec.toNat + 3 < x.x.img.us.length := by omega
  have hwjA : (u64At x.x.img.us (s.regs.rdi.toBitVec.toNat + 2)).toNat = j ∧ True := by
    refine ⟨?_, trivial⟩
    rw [hdi, hpk, BitVec.toNat_ofNat]
    omega
  clear hfl hpk
  have h1 : BitVec.setWidth 32 s.regs.rax.toBitVec = 1#32 := by rw [hrax]; rfl
  xrunH hk stops ["prop_pw__uw", "prop_pw__uw_done"]
  case ht =>
    have hwj := hwjA.1
    have hult : (u64At x.x.img.us (s.regs.rdi.toBitVec.toNat + 2)).ult s.regs.rdx.toBitVec = false := by
      assumption
    have hnlt : ¬ j < kk := by
      have h3 : ¬ ((u64At x.x.img.us (s.regs.rdi.toBitVec.toNat + 2)).toNat <
          s.regs.rdx.toBitVec.toNat) := by simpa [BitVec.ult] using hult
      rw [hwj, hdx] at h3
      exact h3
    have hl0 : lamProjH? 0 vv x.σ = .ok (none, x.σ) := by
      rw [hlpinv, lp_bvar hvc]
      simp only [hnlt, ite_false]
    refine exit_outer (C := cuts W nd x t R ra) (.uwDone ee k inn md φc) rfl
      (fun m' hm' => ⟨?_, ?_, ?_⟩)
    · exact hstop _ hhot rfl rfl rfl rfl (uw_nolp hafn hvhd hfc hl0)
    · show SepProp.Satisfies (HotMem W x R ra t φc) m'
      simp only [HotMem, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2,
        emp_sepConj]
      simp only [hS', hB']
      xsep hm'
    · show 5 * ph + pl k 256 < n
      simp only [ph, pl]
      simp only [ph, pl] at hn
      omega
  case ht =>
    have hwj := hwjA.1
    have hult : (u64At x.x.img.us (s.regs.rdi.toBitVec.toNat + 2)).ult s.regs.rdx.toBitVec = true := by
      assumption
    have hlt : j < kk := by
      have h3 : (u64At x.x.img.us (s.regs.rdi.toBitVec.toNat + 2)).toNat <
          s.regs.rdx.toBitVec.toNat := by simpa [BitVec.ult] using hult
      rw [hwj, hdx] at h3
      exact h3
    have hcne : (s.regs.rcx.toBitVec == s.regs.rdx.toBitVec) = false := by assumption
    have hlne : args.length ≠ kk := by
      intro he
      have : s.regs.rcx.toBitVec = s.regs.rdx.toBitVec := by
        apply BitVec.eq_of_toNat_eq
        rw [hcx, hdx, he]
      rw [this] at hcne
      simp at hcne
    have hl0 : lamProjH? 0 vv x.σ = .ok (some (kk, j), x.σ) := by
      rw [hlpinv, lp_bvar hvc]
      simp only [hlt, ite_true]
    refine exit_outer (C := cuts W nd x t R ra) (.uwDone ee k inn md φc) rfl
      (fun m' hm' => ⟨?_, ?_, ?_⟩)
    · exact hstop _ hhot rfl rfl rfl rfl (uw_lenne hafn hvhd hfc hl0 hargs hlne)
    · show SepProp.Satisfies (HotMem W x R ra t φc) m'
      simp only [HotMem, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2,
        emp_sepConj]
      simp only [hS', hB']
      xsep hm'
    · show 5 * ph + pl k 256 < n
      simp only [ph, pl]
      simp only [ph, pl] at hn
      omega
  case ht =>
    have hz : u64At x.x.img.us (s.regs.rdi.toBitVec.toNat + 2) = 0#64 := by
      assumption
    have hwj := hwjA.1
    have hult : (u64At x.x.img.us (s.regs.rdi.toBitVec.toNat + 2)).ult s.regs.rdx.toBitVec = true := by
      assumption
    have hlt : j < kk := by
      have h3 : (u64At x.x.img.us (s.regs.rdi.toBitVec.toNat + 2)).toNat <
          s.regs.rdx.toBitVec.toNat := by simpa [BitVec.ult] using hult
      rw [hwj, hdx] at h3
      exact h3
    have hceq : s.regs.rcx.toBitVec = s.regs.rdx.toBitVec := by assumption
    have hleq : args.length = kk := by rw [← hcx, ← hdx, hceq]
    have hj0 : j = 0 := by rw [hz] at hwj; simpa using hwj.symm
    subst hj0
    have hl0 : lamProjH? 0 vv x.σ = .ok (some (kk, 0), x.σ) := by
      rw [hlpinv, lp_bvar hvc]
      simp only [hlt, ite_true]
    have hstep : unwrapIdDefsH x.fe (f' + 1) ee x.σ =
        unwrapIdDefsH x.fe f' (args.getD (kk - 1 - 0) ee) x.σ :=
      uw_step hafn hvhd hfc hl0 hargs hleq
    obtain hc2 | ⟨fnee, aee, hvee, hfee, -, -⟩ := ConLecheX86.Prove.F5.Spine.numArgsS_cases hnum
    · obtain ⟨v2, -, -, hm0⟩ := hc2
      omega
    have hpick : args.getD (kk - 1 - 0) ee = aee := by
      rw [← hleq]
      exact args_pick hargs rfl hvee hfee
    rw [hpick] at hstep
    xcut (.take ee fnee aee φc)
    · exact ⟨hkeep, hsiee, hvee, uw_step_uw hmod hstep⟩
    · simp only [HotMem, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2,
        emp_sepConj]
      simp only [hS', hB']
      xsep hm
    · simp only [iph]
      omega
  have hnz : (u64At x.x.img.us (s.regs.rdi.toBitVec.toNat + 2) == 0#64) = false := by
    assumption
  have hwj := hwjA.1
  have hult : (u64At x.x.img.us (s.regs.rdi.toBitVec.toNat + 2)).ult s.regs.rdx.toBitVec = true := by
    assumption
  have hlt : j < kk := by
    have h3 : (u64At x.x.img.us (s.regs.rdi.toBitVec.toNat + 2)).toNat <
        s.regs.rdx.toBitVec.toNat := by simpa [BitVec.ult] using hult
    rw [hwj, hdx] at h3
    exact h3
  have hceq : s.regs.rcx.toBitVec = s.regs.rdx.toBitVec := by assumption
  have hleq : args.length = kk := by rw [← hcx, ← hdx, hceq]
  have hj1 : 1 ≤ j := by
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · exfalso
      have : u64At x.x.img.us (s.regs.rdi.toBitVec.toNat + 2) = 0#64 := by
        apply BitVec.eq_of_toNat_eq
        rw [hwj, h0]; rfl
      rw [this] at hnz
      simp at hnz
    · exact h0
  have hl0 : lamProjH? 0 vv x.σ = .ok (some (kk, j), x.σ) := by
    rw [hlpinv, lp_bvar hvc]
    simp only [hlt, ite_true]
  have hstep : unwrapIdDefsH x.fe (f' + 1) ee x.σ =
      unwrapIdDefsH x.fe f' (args.getD (kk - 1 - j) ee) x.σ :=
    uw_step hafn hvhd hfc hl0 hargs hleq
  rw [← hleq] at hstep
  xcut (.jw ee [] args j j φc)
  · exact ⟨hkeep, hsiee, hwj, hj1, by simp, ⟨args.length, hnum, by omega⟩, hargs,
      uw_step_uw hmod hstep⟩
  · simp only [HotMem, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2,
      emp_sepConj]
    simp only [hS', hB']
    xsep hm
  · simp only [iph]
    omega

/-- **`prop_pw__uw_lpe`**: the λ walk is over. The node it stopped at must be a bound variable whose index
`j` (the 64-bit word at units `cur+2`, `cur+3`, read only for a bound variable, whose node has six units) is
below the binder count `kk`, and the spine's argument count must be `kk`; anything else ends the step with the
term unchanged (`prop_pw__uw_done`). At `j = 0` the argument wanted is the root's own (`prop_pw__uw_take`),
otherwise the walk `prop_pw__uw_j` goes down to it. -/
theorem r_i_lpe {kc : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.PropPw.code kc) (nd : Nat)
    (x : KArgs (KView.withEnv W) HE) (R : SepProp) (ra : Int64) (t : MachineData)
    (ee : Handle) (f k : Nat) (inn : Option (List Handle × Handle)) (md : Mode) (n : Nat)
    (hn : 5 * ph + pl k (512 + 32 * f) ≤ n)
    (vv : Handle) (args : List Handle) (cur : Handle) (v : NodeE) (kk : Nat) (φc : Nat) :
    (icuts W nd x t R ra ee f k inn md).Region
      ((cuts W nd x t R ra).Tgt ((propPwC W nd).Outcome 0 x R ra t) n) (.lpe vv args cur v kk φc) := by
  by_cases hbx : ∃ jj, v = .bvar jj
  · obtain ⟨j, rfl⟩ := hbx
    exact r_i_lpe_bv W hk nd x R ra t ee f k inn md n hn vv args cur j kk φc
  · exact r_i_lpe_nb W hk nd x R ra t ee f k inn md n hn vv args cur v kk φc
      (fun jj he => hbx ⟨jj, he⟩)

/-! ## The fixpoint of the inner table -/

/-- The regions of the inner table, cut by cut. -/
theorem i_regions {kk : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.PropPw.code kk) (nd : Nat)
    (x : KArgs (KView.withEnv W) HE) (R : SepProp) (ra : Int64) (t : MachineData)
    (ee : Handle) (f k : Nat) (inn : Option (List Handle × Handle)) (md : Mode) (n : Nat)
    (hn : 5 * ph + pl k (512 + 32 * f) ≤ n)
    (hnd : 256 ≤ nd)
    (hef : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find")) :
    ∀ i, (icuts W nd x t R ra ee f k inn md).Region
      ((cuts W nd x t R ra).Tgt ((propPwC W nd).Outcome 0 x R ra t) n) i
  | .app cur c φc => r_i_app W hk nd x R ra t ee f k inn md n cur c φc
  | .hd hdh v args φc => r_i_hd W hk nd x R ra t ee f k inn md n hn hdh v args φc
  | .slw hdd cc uss args φc => r_i_slw W hk nd hnd hef x R ra t ee f k inn md n hn hdd cc uss args φc
  | .fnd hd c us cst args φc => r_i_fnd W hk nd x R ra t ee f k inn md n hn hd c us cst args φc
  | .lp vv args cur kk φc => r_i_lp W hk nd x R ra t ee f k inn md n vv args cur kk φc
  | .lpe vv args cur v kk φc => r_i_lpe W hk nd x R ra t ee f k inn md n hn vv args cur v kk φc
  | .jw cur acc args ii jj φc => r_i_j W hk nd x R ra t ee f k inn md n cur acc args ii jj φc
  | .take dd fnn aa φc => r_i_take W hk nd x R ra t ee f k inn md n hn dd fnn aa φc

/-- **From `prop_pw__uw_app`**: the same. -/
theorem runs_i_app {kk : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.PropPw.code kk) (nd : Nat)
    (x : KArgs (KView.withEnv W) HE) (R : SepProp) (ra : Int64) (t : MachineData)
    (ee : Handle) (f k : Nat) (inn : Option (List Handle × Handle)) (md : Mode) (n : Nat)
    (hn : 5 * ph + pl k (512 + 32 * f) ≤ n)
    (hnd : 256 ≤ nd)
    (hef : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (cur : Handle) (c φc : Nat)
    {s : MachineData} (hpre : PreIApp W nd x t φc ee f k inn md cur c s)
    (hmem : SepProp.Satisfies (HotMem W x R ra t φc) s.dmem) :
    Runs (Kraken.Labels.label! "prop_pw__uw_app") s
      ((cuts W nd x t R ra).Tgt ((propPwC W nd).Outcome 0 x R ra t) n) :=
  (icuts W nd x t R ra ee f k inn md).runs_label
    (i_regions W hk nd x R ra t ee f k inn md n hn hnd hef) (.app cur c φc) rfl hpre hmem

/-- **From `prop_pw__uw_hd`**: the same. -/
theorem runs_i_hd {kk : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.PropPw.code kk) (nd : Nat)
    (x : KArgs (KView.withEnv W) HE) (R : SepProp) (ra : Int64) (t : MachineData)
    (ee : Handle) (f k : Nat) (inn : Option (List Handle × Handle)) (md : Mode) (n : Nat)
    (hn : 5 * ph + pl k (512 + 32 * f) ≤ n)
    (hnd : 256 ≤ nd)
    (hef : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hdh : Handle) (v : NodeE) (args : List Handle) (φc : Nat)
    {s : MachineData} (hpre : PreIHd W nd x t φc ee f k inn md hdh v args s)
    (hmem : SepProp.Satisfies (HotMem W x R ra t φc) s.dmem) :
    Runs (Kraken.Labels.label! "prop_pw__uw_hd") s
      ((cuts W nd x t R ra).Tgt ((propPwC W nd).Outcome 0 x R ra t) n) :=
  (icuts W nd x t R ra ee f k inn md).runs_label
    (i_regions W hk nd x R ra t ee f k inn md n hn hnd hef) (.hd hdh v args φc) rfl hpre hmem

/-- **The region of the cut `.uw` of `prop_pw`'s own table**, from the regions of the inner table. One
step of the unwrap walk starts the spine walk at `rdi = rsi = ee` with `rcx = 0`; an application node falls
through to `prop_pw__uw_app`, anything else goes to `prop_pw__uw_hd` with its tag in `eax` and an empty
argument list. The two hypotheses are the `env_find` call's. -/
theorem r_uw {kc : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.PropPw.code kc) (nd : Nat)
    (x : KArgs (KView.withEnv W) HE) (R : SepProp) (ra : Int64) (t : MachineData)
    (ee : Handle) (f k : Nat) (inn : Option (List Handle × Handle)) (md : Mode) (φc : Nat)
    (hnd : 256 ≤ nd)
    (hef : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find")) :
    (cuts W nd x t R ra).Region ((propPwC W nd).Outcome 0 x R ra t) (.uw ee f k inn md φc) := by
  xenter hk
  obtain ⟨hhot, hsi, h10, hk32, h11, hf1, hf4, hlee, h8, h9, hgoal⟩ := hpre
  obtain ⟨hsp, hdf, hkept, hsaved, h14, h15, hal, hneed, harea, hlim, hφt, hrep, hacc, hφc⟩ := hhot
  have hhot : Hot W nd x t φc s :=
    ⟨hsp, hdf, hkept, hsaved, h14, h15, hal, hneed, harea, hlim, hφt, hrep, hacc, hφc⟩
  have hkeep : IKeep W nd x t φc ee f k inn md s :=
    ⟨hhot, hsi, h10, hk32, h11, hf1, hf4, hlee, h8, h9⟩
  have hB' : x.B = s.regs.r15.toBitVec := by rw [hsaved.2.2.2.2.2, h15]
  have hS' : x.S = s.regs.r14.toBitVec := by rw [hsaved.2.2.2.2.1, h14]
  have hB : RdOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := by
    rw [← hB']; exact RdOK.of_wr hacc.1.2.1
  obtain ⟨vee, hvee⟩ := Option.isSome_iff_exists.mp hlee
  obtain ⟨-, -, -, -, he32⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hrep.1 hvee
  have hspan : ee + 3 ≤ x.x.img.us.length := viewE_span hrep.1 hvee
  have hdi : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rsi.toBitVec)).toNat = ee :=
    zext32 hsi he32
  have hdlt : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rsi.toBitVec)).toNat
      < x.x.img.us.length := by
    (try simp only [handle_eq] at hdi hspan ⊢); omega
  simp only [HotMem, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
  simp only [hS', hB']
  xrunH hk stops ["prop_pw__uw_app", "prop_pw__uw_hd"]
  case ht =>
    have hne5 : (BitVec.setWidth 32 (BitVec.setWidth 8 (x.x.img.us.getD
        (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rsi.toBitVec)).toNat 0#32)) == 5#32) = false := by
      assumption
    rw [hdi] at hne5
    have hteb := tag_ne hrep.1.arena hvee hne5
    have hna : ∀ p q, vee ≠ .app p q := by
      rintro p q rfl
      exact hteb (by simp [tagOf])
    refine exit_runs fun m hm => ?_
    refine runs_i_hd W hk nd x R ra t ee f k inn md _ (Nat.le_refl _) hnd hef ee vee [] φc
      ⟨hkeep, hdi, ?_, hvee, ?_, ?_, ?_, hgoal⟩ ?_
    · exact ConLecheX86.Prove.F5.Spine.appFnS_other hvee hna
    · rw [sw32, hdi]
      exact tag_val hrep.1.arena hvee
    · exact ConLecheX86.Prove.F5.Spine.appArgsAccS_other hvee hna []
    · simp
    · show SepProp.Satisfies (HotMem W x R ra t φc) m
      simp only [HotMem, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2,
        emp_sepConj]
      simp only [hS', hB']
      xsep hm
  have heq : BitVec.setWidth 32 (BitVec.setWidth 8 (x.x.img.us.getD
      (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rsi.toBitVec)).toNat 0#32)) = 5#32 := by
    assumption
  rw [hdi] at heq
  have hte := tag_of hrep.1.arena hvee (by decide) heq
  obtain ⟨fn, aa, rfl⟩ := (ConLecheX86.Prove.F5.Spine.tag_app_iff vee).mp hte
  refine exit_runs fun m hm => ?_
  refine runs_i_app W hk nd x R ra t ee f k inn md _ (Nat.le_refl _) hnd hef ee 0 φc
    ⟨hkeep, hdi, ⟨fn, aa, hvee⟩, ?_, ?_, rfl, ?_, hgoal⟩ ?_
  · simp
  · (try simp only [handle_eq] at he32 ⊢); omega
  · simp
  · show SepProp.Satisfies (HotMem W x R ra t φc) m
    simp only [HotMem, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2,
      emp_sepConj]
    simp only [hS', hB']
    xsep hm

end Regions

end ConLecheX86.F2.Prove.F7.Pw164
