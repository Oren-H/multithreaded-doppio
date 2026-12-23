import ConLecheX86.F2.Prove.Kept.RuleBodyAtFacts
import ConLecheX86.Prove.Env.TableLemmas
import ConLecheX86.Prove.Kit.Atoms
import X86WP.Heap.LendContract
import ConLecheX86.Prove.F5c.LPLend
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F9.PinsB.Iface
import ConLecheX86.F2.Prove.F9.PinsC.Iface
import ConLecheX86.F2.Prove.Kept.LeqvGet
import ConLecheX86.F2.Prove.Kept.RuleBodyAtC
import ConLecheX86.F2.Prove.Kept.RuleBodyAtCode
import ConLecheX86.F2.Prove.Kept.RuleGet
import ConLecheX86.F2.Prove.Kept.RulePutC
import ConLecheX86.F2.Prove.F5c.Contracts
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.Store.MkApp2Kids
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.Walk
open ConLecheX86.Prove.F7 (cStackSlack LimitCell)
open ConLecheX86.F2.Prove.F7 (StoreStep2)
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvAcc FuelCell CRecAt CRecOK ListAt u32At RuleAt KindAt)
open ConLecheX86.F2.Prove.Env (EnvRep envFindC FindArgs)
open ConLecheX86.Prove.F5c (StackCells StackFit WalkCells)

namespace ConLecheX86.F2.Prove.Kept.RBA
variable [XHost]

/-- **The callees of `rule_body_at`**: `rule_get`
(its record contract `ruleGetC`, CARRIED: T10 only), `rule_put`, `env_find`, `inst_lparams`. -/
structure RbaCallees (V : Tables2) : Prop where
  get : ConLecheX86.Prove.Kept.ruleGetC.Meets 0 (Kraken.Labels.label! "rule_get")
  put : ConLecheX86.F2.Prove.Kept.rulePutC.Meets 0 (Kraken.Labels.label! "rule_put")
  find : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find")
  ilp : (ConLecheX86.F2.Prove.F5c.ilpC V).Meets 0 (Kraken.Labels.label! "inst_lparams")

end ConLecheX86.F2.Prove.Kept.RBA

namespace ConLecheX86.F2.Prove.Kept.RBA.Proof
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Kept ConLecheX86.Prove.Kept.RBA

open ConLecheX86.Prove.Kept (DImg DOK DCells ruleRead ruleHash keyW RArgs ruleGetC)
open ConLecheX86.F2.Prove.Kept (PArgs rulePutC)
open ConLecheX86.F2.Prove.Kept.RBA.Facts
open_if_ns ConLecheX86.F2.Prove.Kept.RBA

variable [XHost]

/-- The entry's facts, at every cut. -/
def TFacts (V : Tables2) (x : RbaArgs V) (t : MachineData) : Prop :=
  t.df = false ∧ (rbaC V).args x t ∧ (rbaC V).acc x t ∧ t.regs.rsp.toBitVec.toNat % 16 = 8

def MCells {V : Tables2} (x : RbaArgs V) (t : MachineData) (f : Nat) (ovl : Bool) : SepProp :=
  StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ V.cells t.regs.r14.toBitVec x.vi ∗
    (cB x.e ovl ↦₆₄* cW x.e ovl) ∗ cRest t.regs.r14.toBitVec x.e ovl ∗ FuelCell t.regs.r14.toBitVec f ∗
    LimitCell t.regs.r14.toBitVec x.lim ∗ WalkCells t.regs.r14.toBitVec x.gen x.wbase x.ws ∗
    DCells t.regs.r14.toBitVec 904#64 608#64 616#64 x.rt

def Found (V : Tables2) (x : RbaArgs V) (t s : MachineData) (f : Nat) (ovl : Bool) (o : Nat) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 24#64 ∧ s.regs.rbx.toBitVec.toNat = x.c ∧
    s.regs.rbp.toBitVec.toNat = x.cj ∧ s.regs.r12.toBitVec.toNat = x.us ∧ s.regs.r13 = t.regs.r13 ∧
    s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧ TFacts V x t ∧ f ≤ x.f ∧
    ruleRead x.rt x.c x.cj x.us = 0 ∧ s.regs.rax.toBitVec.toNat = (cB x.e ovl).toNat + 8 * o ∧
    s.regs.rdx.toBitVec = cB x.e ovl

/-- The record of `c`: a recursor's, at word `o` of its list. -/
def RecF {V : Tables2} (x : RbaArgs V) (ovl : Bool) (o : Nat) (cv : CValH) (mI rP : Nat) (isK : Bool)
    (rules : List RecRuleH) : Prop :=
  x.env.findV x.st x.c = some (.recInfo cv mI rP isK rules) ∧
    CRecOK (cW x.e ovl) (cL x.e ovl) o (.recInfo cv mI rP isK rules)

inductive Cut
  | entry
  | scan (f : Nat) (ovl : Bool) (o i : Nat)
  | lam (f : Nat) (ovl : Bool) (o n h : Nat)
  | walked (f : Nat) (ovl : Bool) (o b : Nat)
  | m (f : Nat) (ovl : Bool) (o b : Nat)

def cuts (V : Tables2) (x : RbaArgs V) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab
    | .entry => "rule_body_at" | .scan .. => "rule_body_at__scan" | .lam .. => "rule_body_at__lam"
    | .walked .. => "rule_body_at__walked" | .m .. => "rule_body_at__m"
  pre
    | .entry => fun s => s = t ∧ TFacts V x t
    | .scan f ovl o i => fun s => Found V x t s f ovl o ∧ ∃ cv mI rP isK rules, RecF x ovl o cv mI rP isK rules ∧
        i < rules.length ∧ s.regs.rcx.toBitVec.toNat = rules.length - i ∧
        s.regs.rsi.toBitVec.toNat = (cB x.e ovl).toNat + 8 * (fld ((cW x.e ovl).getD (o + 4) 0) 32 32 + 2 * i) ∧
        ∀ r ∈ rules.take i, (r.ctor == x.cj) = false
    | .lam f ovl o n h => fun s => Found V x t s f ovl o ∧ ∃ cv mI rP isK rules rl,
        RecF x ovl o cv mI rP isK rules ∧ rules.find? (fun r' => r'.ctor == x.cj) = some rl ∧ 0 < n ∧ n < 2 ^ 33 ∧
        s.regs.r8.toBitVec.toNat = n ∧ s.regs.rcx.toBitVec.toNat = h ∧ (x.st.decodeE h).isSome ∧
        ConLecheX86.Model.Red.lamBodyS x.st (rP + rl.nfields) rl.rhs = ConLecheX86.Model.Red.lamBodyS x.st n h
    | .walked f ovl o b => fun s => Found V x t s f ovl o ∧ ∃ cv mI rP isK rules rl,
        RecF x ovl o cv mI rP isK rules ∧ rules.find? (fun r' => r'.ctor == x.cj) = some rl ∧
        ConLecheX86.Model.Red.lamBodyS x.st (rP + rl.nfields) rl.rhs = some b ∧
        s.regs.rcx.toBitVec.toNat = b ∧ (x.st.decodeE b).isSome
    | .m f ovl o b => fun s => s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 24#64 ∧
        s.regs.rbx.toBitVec.toNat = x.c ∧ s.regs.rbp.toBitVec.toNat = x.cj ∧ s.regs.r12.toBitVec.toNat = x.us ∧
        s.regs.r13 = t.regs.r13 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
        TFacts V x t ∧ f ≤ x.f ∧ ruleRead x.rt x.c x.cj x.us = 0 ∧ ∃ cv mI rP isK rules rl usL,
        RecF x ovl o cv mI rP isK rules ∧ rules.find? (fun r' => r'.ctor == x.cj) = some rl ∧
        ConLecheX86.Model.Red.lamBodyS x.st (rP + rl.nfields) rl.rhs = some b ∧
        s.regs.rcx.toBitVec.toNat = b ∧ (x.st.decodeE b).isSome ∧ x.st.viewLs? x.us = some usL ∧
        s.regs.rdi.toBitVec = cB x.e ovl + BitVec.ofNat 64 (4 * (2 * fld ((cW x.e ovl).getD (o + 1) 0) 32 32 + 1)) ∧
        s.regs.rsi.toBitVec = t.regs.r15.toBitVec + BitVec.ofNat 64 (4 * (x.us + 4)) ∧
        s.regs.rdx.toBitVec.toNat = min cv.lps.length usL.length
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((rbaC V).pre x t.noMem ∗ R))
    | .scan f ovl _ _ | .lam f ovl _ _ _ | .walked f ovl _ _ | .m f ovl _ _ => fun _ => SepProp.Satisfies
        ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ConLecheX86.Prove.F5c.ILPTop.Pushed3 t ∗ StackCells x.lo (t.regs.rsp.toBitVec - 32#64) ∗
          memRegion (t.regs.rsp.toBitVec - 32#64) 8 ∗ (MCells x t f ovl ∗ R))
  meas
    | .entry => fun _ => 2 ^ 36
    | .scan _ _ _ i => fun _ => 2 ^ 34 + 2 ^ 32 - i
    | .lam _ _ _ n _ => fun _ => n + 1
    | .walked .. => fun _ => 1
    | .m .. => fun _ => 0

theorem pre_eq (V : Tables2) (x : RbaArgs V) (t : MachineData) :
    (rbaC V).pre x t.noMem = RbaMem x t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rsp.toBitVec x.img x.vi x.f
      x.gen x.ws x.rt := rfl

theorem rbaMem_eq {V : Tables2} (x : RbaArgs V) (B S r : BitVec 64) (img : StoreImg2) (vi : V.Img) (f : Nat)
    (gen : BitVec 32) (ws : List (BitVec 64)) (rt : DImg) :
    RbaMem x B S r img vi f gen ws rt = (StoreCells2 B S img ∗ V.cells S vi ∗ EnvCells S x.e ∗ FuelCell S f ∗
      LimitCell S x.lim ∗ WalkCells S gen x.wbase ws ∗ DCells S 904#64 608#64 616#64 rt ∗ StackCells x.lo r) := rfl

theorem get_pre (x : RArgs) (t : MachineData) :
    ruleGetC.pre x t = DCells t.regs.r14.toBitVec 904#64 608#64 616#64 x.tab := rfl

theorem get_post (x : RArgs) (t s : MachineData) :
    ruleGetC.post x t s = DCells t.regs.r14.toBitVec 904#64 608#64 616#64 x.tab := rfl

/-- A name node or a level list node is a handle below `2^32`. -/
theorem node_lt {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} {v : Node}
    (hv : st.node? h = some v) : h < 2 ^ 32 := by
  obtain ⟨ent, hent, -⟩ := node?_eq_some hv
  have h1 : h < st.top := lt_top_of_nodes hok.wf hent
  have h2 := hok.wf.top_le
  have h3 := hok.wf.cap_le
  omega

theorem ls_node {st : Store} {us : Handle} (h : (st.viewLs? us).isSome) : ∃ l, st.node? us = some (.ls l) := by
  unfold Store.viewLs? at h
  split at h
  · rename_i l hl; exact ⟨l, hl⟩
  · cases h

theorem ruleRead_lt (t : DImg) (c cj us : Nat) : ruleRead t c cj us < 2 ^ 32 := by
  unfold ruleRead
  split
  · have := (t.w1 (t.slotOf (ruleHash c cj us))).isLt; omega
  · omega

theorem find_pre (x : FindArgs) (t : MachineData) :
    envFindC.pre x t = (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗
      EnvCells t.regs.r14.toBitVec x.e ∗ FuelCell t.regs.r14.toBitVec x.f) := rfl

theorem env_eq (S : BitVec 64) (e : EnvImg) (ovl : Bool) :
    EnvCells S e = ((cB e ovl ↦₆₄* cW e ovl) ∗ cRest S e ovl) :=
  SepProp.Entails.antisymm (env_to_split S e ovl) (env_of_split S e ovl)

theorem zext_toNat {r : BitVec 64} {n : Nat} (h : r.toNat = n) (hn : n < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 r)).toNat = n := by
  simp only [BitVec.toNat_setWidth]; omega

omit [XHost] in
theorem sw32_zero {r : BitVec 64} (hr : r.toNat < 2 ^ 32) (h : BitVec.setWidth 32 r = 0#32) : r.toNat = 0 := by
  have h2 := congrArg BitVec.toNat h
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h2
  omega

omit [XHost] in
theorem sw32_nz {r : BitVec 64} (hr : r.toNat < 2 ^ 32) (h : (BitVec.setWidth 32 r == 0#32) = false) :
    r.toNat ≠ 0 := by
  intro h0
  have : BitVec.setWidth 32 r = 0#32 := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  rw [this] at h; simp at h

omit [XHost] in
theorem off_eq {r b : BitVec 64} {j c : Nat} (hr : r.toNat = b.toNat + 8 * j) (hb : b.toNat + 8 * j + c < 2 ^ 64) :
    (r + BitVec.ofNat 64 c - b).toNat = 8 * j + c := by
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; omega

omit [XHost] in
theorem off_eq0 {r b : BitVec 64} {j : Nat} (hr : r.toNat = b.toNat + 8 * j) (hb : b.toNat + 8 * j < 2 ^ 64) :
    (r - b).toNat = 8 * j := by
  simp only [BitVec.toNat_sub]; omega

omit [XHost] in
theorem mcells_eq {V : Tables2} (x : RbaArgs V) (t : MachineData) (f : Nat) (ovl : Bool) :
    MCells x t f ovl = (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ V.cells t.regs.r14.toBitVec x.vi ∗
    (cB x.e ovl ↦₆₄* cW x.e ovl) ∗ cRest t.regs.r14.toBitVec x.e ovl ∗ FuelCell t.regs.r14.toBitVec f ∗
    LimitCell t.regs.r14.toBitVec x.lim ∗ WalkCells t.regs.r14.toBitVec x.gen x.wbase x.ws ∗
    DCells t.regs.r14.toBitVec 904#64 608#64 616#64 x.rt) := rfl

omit [XHost] in
/-- The rules' base: `rdx + 8 * (u32 at the high half)` as a number. -/
theorem rules_addr {d b w : BitVec 64} {L : Nat} (hd : d = b) (hb : b.toNat + 8 * L ≤ 2 ^ 64)
    (hw : fld w 32 32 + 2 ≤ L) :
    (d + BitVec.setWidth 64 (BitVec.setWidth 32 (w >>> 32)) * 8#64).toNat = b.toNat + 8 * (fld w 32 32 + 2 * 0) := by
  subst hd
  have h1 := ConLecheX86.Prove.Env.TblWord.sw_hi w
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, h1]
  omega

omit [XHost] in
theorem sw_hi4 (w : BitVec 64) : (BitVec.setWidth 64 (BitVec.setWidth 32 (w >>> (8 * 4)))).toNat = fld w 32 32 :=
  ConLecheX86.Prove.Env.TblWord.sw_hi w

omit [XHost] in
theorem fld32_lt (w : BitVec 64) (lo : Nat) : fld w lo 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)

omit [XHost] in
theorem add_hi (w1 w2 : BitVec 64) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (w1 >>> (8 * 4))) +
      BitVec.setWidth 64 (BitVec.setWidth 32 (w2 >>> (8 * 4)))).toNat = fld w1 32 32 + fld w2 32 32 := by
  rw [BitVec.toNat_add, sw_hi4, sw_hi4]
  have := fld32_lt w1 32; have := fld32_lt w2 32
  omega

omit [XHost] in
theorem cmp32_eq {w r : BitVec 64} {a b : Nat} (hw : fld w 0 32 = a) (hr : r.toNat = b) (hb : b < 2 ^ 32)
    (h : BitVec.setWidth 32 w = BitVec.setWidth 32 r) : a = b := by
  have h2 := congrArg BitVec.toNat h
  simp only [BitVec.toNat_setWidth] at h2
  simp only [ConLecheX86.Prove.Store.fld, Nat.pow_zero, Nat.div_one] at hw
  omega

omit [XHost] in
theorem cmp32_ne {w r : BitVec 64} {a b : Nat} (hw : fld w 0 32 = a) (hr : r.toNat = b) (hb : b < 2 ^ 32)
    (h : (BitVec.setWidth 32 w == BitVec.setWidth 32 r) = false) : a ≠ b := by
  intro hab
  have h1 : BitVec.setWidth 32 w = BitVec.setWidth 32 r := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth]
    simp only [ConLecheX86.Prove.Store.fld, Nat.pow_zero, Nat.div_one] at hw
    omega
  rw [h1] at h; simp at h

omit [XHost] in
theorem ne1_32 {r : BitVec 64} {n : Nat} (hr : r.toNat = n) (hn : n < 2 ^ 32)
    (h : (BitVec.setWidth 32 r == 1#32) = false) : n ≠ 1 := by
  intro h1
  have : BitVec.setWidth 32 r = 1#32 := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  rw [this] at h; simp at h

omit [XHost] in
theorem dec32 {r : BitVec 64} {n : Nat} (hr : r.toNat = n) (h1 : 1 ≤ n) (hn : n < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 r - 1#32)).toNat = n - 1 := by
  simp only [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

omit [XHost] in
theorem sum_zero {a b : BitVec 64} {n : Nat} (hn : (a + b).toNat = n) (h : a + b = 0#64) : n = 0 := by
  rw [h] at hn; simpa using hn.symm

omit [XHost] in
theorem sum_nz {a b : BitVec 64} {n : Nat} (hn : (a + b).toNat = n) (h : (a + b == 0#64) = false) : n ≠ 0 := by
  intro h0
  have : a + b = 0#64 := by apply BitVec.eq_of_toNat_eq; rw [hn, h0]; rfl
  rw [this] at h; simp at h

omit [XHost] in
theorem ne1_64 {r : BitVec 64} {n : Nat} (hr : r.toNat = n) (h : (r == 1#64) = false) : n ≠ 1 := by
  intro h1
  have : r = 1#64 := BitVec.eq_of_toNat_eq (by rw [hr, h1]; rfl)
  rw [this] at h; simp at h

omit [XHost] in
theorem eq1_64 {r : BitVec 64} {n : Nat} (hr : r.toNat = n) (h : r = 1#64) : n = 1 := by
  subst h; rw [← hr]; rfl

omit [XHost] in
theorem dec64 {r : BitVec 64} {n : Nat} (hr : r.toNat = n) (h1 : 1 ≤ n) : (r - 1#64).toNat = n - 1 := by
  rw [BitVec.toNat_sub, hr]; simp only [BitVec.toNat_ofNat]; have := r.isLt; omega

/-- A return of `rule_body_at`: the contract's outcome. -/
theorem rba_ret {V : Tables2} {x : RbaArgs V} {R : SepProp} {ra : Int64} {t st : MachineData}
    (st' : Store) (img' : StoreImg2) (vi' : V.Img) (ws' : List (BitVec 64)) (gen' : BitVec 32) (f' : Nat)
    (rt' : DImg)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : RbaPost x t.regs.r14.toBitVec st.regs.rax.toBitVec.toNat st' img' vi' ws' gen' f' rt')
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      (RbaMem x t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rsp.toBitVec img' vi' f' gen' ws' rt' ∗ R)) :
    (rbaC V).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by omega)
  simp only [BitVec.sub_zero, memRegion_zero, emp_sepConj]
  refine Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_left ?_)) hm
  exact Entails.sepExists_right st' (Entails.sepExists_right img' (Entails.sepExists_right vi'
    (Entails.sepExists_right ws' (Entails.sepExists_right gen' (Entails.sepExists_right f'
      (Entails.sepExists_right rt' (SepProp.pure_intro hres)))))))

/-- `rba_ret` with the area as its lower part, the return slot and the three pushed words. -/
theorem rba_ret2 {V : Tables2} {x : RbaArgs V} {R : SepProp} {ra : Int64} {t st : MachineData}
    (st' : Store) (img' : StoreImg2) (vi' : V.Img) (ws' : List (BitVec 64)) (gen' : BitVec 32) (f' : Nat)
    (rt' : DImg) (a b c : BitVec 64) (hfit : x.lo.toNat + 32 ≤ t.regs.rsp.toBitVec.toNat)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : RbaPost x t.regs.r14.toBitVec st.regs.rax.toBitVec.toNat st' img' vi' ws' gen' f' rt')
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ V.cells t.regs.r14.toBitVec vi' ∗
        EnvCells t.regs.r14.toBitVec x.e ∗ FuelCell t.regs.r14.toBitVec f' ∗ LimitCell t.regs.r14.toBitVec x.lim ∗
        WalkCells t.regs.r14.toBitVec gen' x.wbase ws' ∗ DCells t.regs.r14.toBitVec 904#64 608#64 616#64 rt' ∗
        (StackCells x.lo (t.regs.rsp.toBitVec - 32#64) ∗ (memRegion (t.regs.rsp.toBitVec - 32#64) 8 ∗
          (((t.regs.rsp.toBitVec - 24#64) ↦₆₄ a) ∗ (((t.regs.rsp.toBitVec - 16#64) ↦₆₄ b) ∗
            ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ c)))))) ∗ R)) :
    (rbaC V).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine rba_ret st' img' vi' ws' gen' f' rt' hrsp hdf hsaved hkept hres (Satisfies.mono ?_ hm)
  rw [rbaMem_eq]
  exact sepConj_mono_right (sepConj_mono_left (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
      (ConLecheX86.Prove.F5c.ILPTop.stack_close hfit a b c)))))))))

/-- A give-up: the `ends` outcome. -/
theorem rba_exh {V : Tables2} {x : RbaArgs V} {R : SepProp} {ra : Int64} {t st : MachineData} {a : Int64}
    (hg : GiveUp a) (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15) (hdf : st.df = false)
    (hkept : Kept t st) (hm : st.dmem ⊨ anyHeap ∗ R) :
    (rbaC V).Outcome 0 x R ra t ⟨st, a⟩ :=
  Or.inr ⟨⟨hg, h14, h15, hdf, hkept⟩, hm⟩

/-- The frame absorbed: every assertion `A₁ ∗ (A₂ ∗ ... (Aₙ ∗ R))` gives `anyHeap ∗ R`. -/
macro "absorb" hm:ident : tactic => `(tactic| (
  have h1 := ConLecheX86.Prove.F5c.ILPGo.any_frame $hm
  repeat (first | exact h1 | replace h1 := ConLecheX86.Prove.F5c.ILPGo.any_absorb h1)))

section LP
open ConLecheX86.Link ConLecheX86.Prove.F5c

omit [XHost] in
theorem ls_facts {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {us : Nat} {usL : List Handle}
    (hv : st.viewLs? us = some usL) :
    u64At img.us (us + 2) = BitVec.ofNat 64 usL.length ∧
      usL.length < 2 ^ 32 ∧ us + 4 + usL.length ≤ img.top ∧ us + 4 ≤ img.top ∧
      (∀ i, i < usL.length → (img.us.getD (us + 4 + i) 0#32).toNat = usL.getD i 0) ∧
      (∀ v ∈ usL, (st.decodeL v).isSome) := by
  obtain ⟨usL', hv', hall⟩ := lp_ls_kids (decodeLs_isSome_of_view hok.wf hv)
  rw [hv] at hv'
  have e := Option.some.inj hv'
  subst e
  obtain ⟨ent, hent, hnode⟩ := node?_eq_some (node?_of_viewLs hv)
  have hf := (hok.arena.node us ent hent).2
  rw [hnode] at hf
  obtain ⟨hcnt, hhs⟩ := hf
  have hsp := (hok.wf2.span us ent hent).2
  rw [hnode] at hsp
  have hfit := hok.wf2.fits us ent hent
  rw [hnode] at hfit
  have hfit' : usL.length < 2 ^ 32 := of_decide_eq_true hfit
  have hw : (Node.ls usL).units = 2 * (2 + (usL.length + 1) / 2) := rfl
  rw [hw] at hsp
  have htop := hok.top
  refine ⟨hcnt, hfit', ?_, ?_, ?_, hall⟩
  · simp only [Handle] at hsp; omega
  · simp only [Handle] at hsp; omega
  · intro i hi
    rw [show usL.getD i 0 = usL[i] by simp [List.getD_eq_getElem?_getD, hi]]
    exact hhs i hi

omit [XHost] in
/-- The u32 number `m + 1` of a counted list at word `p` is the u32 cell `2 p + 1 + m`. -/
theorem u32Of_at (ws : List (BitVec 64)) (p m : Nat) : u32Of ws (2 * p + 1 + m) = u32At ws p (m + 1) := by
  unfold u32Of u32At Store.fld
  rw [show (2 * p + 1 + m) / 2 = p + (m + 1) / 2 by omega, show (2 * p + 1 + m) % 2 = (m + 1) % 2 by omega]
  rfl

omit [XHost] in
theorem crec_lps {xws : List (BitVec 64)} {xlim o : Nat} {c : CInfoH} (hc : CRecOK xws xlim o c)
    (hl : xlim ≤ xws.length) :
    u32At xws (Store.fld (xws.getD (o + 1) 0) 32 32) 0 = c.cv.lps.length ∧
      2 * Store.fld (xws.getD (o + 1) 0) 32 32 + 1 + c.cv.lps.length ≤ 2 * xws.length ∧
      Store.fld (xws.getD (o + 1) 0) 32 32 < xws.length ∧
      (∀ i, i < c.cv.lps.length →
        u32Of xws (2 * Store.fld (xws.getD (o + 1) 0) 32 32 + 1 + i) = c.cv.lps.getD i 0) ∧
      o + 6 ≤ xws.length := by
  obtain ⟨ho, -, ⟨hb, hcnt, hhs⟩, -, -⟩ := hc
  unfold ConLecheX86.Prove.Env.listWords at hb
  refine ⟨hcnt, by omega, by omega, ?_, by omega⟩
  intro i hi
  rw [u32Of_at, hhs i hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

def ILPBnd : Prop :=
  ∀ {st st1 : Store} {ks us : List Handle} {e r : Handle}, st.WF2 → LvOK ks us st = true →
    (st.decodeE e).isSome → instLPWTF2 memoAlways st ks us e = some (r, st1) → 0 < r ∧ r < 2 ^ 32

omit [XHost] in
theorem nw_lt {st : Store} {img : StoreImg2} {h : Nat} {v : NodeN} (hok : StoreImgOK2 st img)
    (hn : st.node? h = some (.n v)) : h + 4 < img.us.length := by
  obtain ⟨ent, hent, hev⟩ := node?_eq_some hn
  have hsp : h + ent.node.units ≤ st.top := (hok.wf2.span h ent hent).2
  have hw : 3 ≤ ent.node.words := by
    rw [hev]; cases v <;> simp [Node.words]
  have hu : ent.node.units = 2 * ent.node.words := by
    rw [hev]; simp only [Node.units, Node.small, Bool.false_eq_true, if_false]
  have htl : st.top ≤ st.cap := hok.wf2.top_le
  have hlen : img.us.length = st.cap := hok.arena.len
  rw [hu] at hsp
  omega

end LP

set_option maxHeartbeats 4000000 in
theorem r_entry {V : Tables2} {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Kept.RBACode.code k) (cal : RbaCallees V)
    (x : RbaArgs V) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V x R ra t).Region ((rbaC V).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hst, hF⟩ := hpre
  subst hst
  obtain ⟨hdf, ⟨hP, hdi, hsi, hdx, hfit⟩, ⟨hacc, hvacc, hEacc, hwacc, hracc, harea⟩, hal⟩ := id hF
  obtain ⟨hok, hvok, hrep, ⟨vc, hc⟩, ⟨vcj, hcj⟩, hus, hf64, hdec, hwl, hwb, hsl, hdok⟩ := id hP
  obtain ⟨hwS, hwB, hwA, hwL, hwP⟩ := id hacc
  have hc32 := node_lt hok hc
  have hcj32 := node_lt hok hcj
  obtain ⟨usl, husn⟩ := ls_node hus
  have hus32 := node_lt hok husn
  have hfit32 : x.lo.toNat + 32 ≤ s.regs.rsp.toBitVec.toNat := by have := hfit.2; omega
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 64) hfit.2
  rw [pre_eq, rbaMem_eq, ConLecheX86.Prove.F5c.ILPTop.stack4 hfit32]
  xrun hk
  xcallRe cal.get with (⟨x.rt, x.c, x.cj, x.us⟩ : RArgs)
  case room => exact 8
  case hroom => omega
  case hD => decide
  case hmem =>
    rw [get_pre]
    simp only [callEntry, Reg64s.get64, Reg64s.set64]
    rw [show s.regs.rsp.toBitVec - 24#64 - BitVec.ofNat 64 8 = s.regs.rsp.toBitVec - 32#64 by bv_omega]
    xent
  case hal => show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0; bv_omega
  case hdf => exact hdf
  case hargs =>
    simp only [callEntry, Reg64s.get64, Reg64s.set64]
    exact ⟨hdi, hsi, hdx, hc32, hcj32, hus32, hdok⟩
  case hacc =>
    exact ⟨RdOK.of_wr hwS, RdOK.of_wr hracc⟩
  case hstk =>
    simp only [Reg64s.get64]
    refine ⟨hsr.within ?_, hsw.within ?_⟩ <;> bv_omega
  case hend => intro _ _ _ h; exact h.elim
  case hret =>
    intro s' hres
    have hrr : s'.regs.rax.toBitVec.toNat = ruleRead x.rt x.c x.cj x.us := hres
    have hrr32 := ruleRead_lt x.rt x.c x.cj x.us
    rw [get_post]
    xrun hk
    ·
      have hz : ruleRead x.rt x.c x.cj x.us = 0 := by
        rw [← hrr]; exact sw32_zero (by omega) (by assumption)
      xcallRe cal.find with (⟨x.st, x.env, x.img, x.e, x.c, 0, x.f⟩ : FindArgs)
      case room => exact 8
      case hroom => omega
      case hD => decide
      case hmem =>
        rw [find_pre]
        simp only [callEntry, Reg64s.get64, Reg64s.set64]
        rw [show s.regs.rsp.toBitVec - 24#64 - BitVec.ofNat 64 8 = s.regs.rsp.toBitVec - 32#64 by bv_omega]
        xent
      case hal => show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0; bv_omega
      case hdf => rfl
      case hargs =>
        simp only [callEntry, Reg64s.get64, Reg64s.set64]
        exact ⟨⟨hok, hrep, ⟨vc, hc⟩, zext_toNat hdi hc32⟩, hf64⟩
      case hacc => exact ⟨hacc, hEacc⟩
      case hstk =>
        simp only [Reg64s.get64]
        refine ⟨hsr.within ?_, hsw.within ?_⟩ <;> bv_omega
      case hend =>
        intro ra' a' s'' hends hm'
        obtain ⟨hg, h14', h15', hdf', hk'⟩ := hends
        refine Runs.done (Or.inl (rba_exh hg h14' h15' hdf' hk' ?_))
        absorb hm'
      case hret =>
        intro s'' hres2
        simp only [envFindC]
        refine ConLecheX86.Prove.F5c.ILPTop.wpS_open1 fun f' =>
          ConLecheX86.Prove.F5c.ILPTop.wpS_pure1 fun hf' => ?_
        obtain ⟨hfind, -⟩ := hres2
        dsimp only [afterCall, MachineData.noMem] at hfind
        xrun hk
        ·
          xend
          exact rba_exh GiveUp.exhausted rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ (by absorb hm)
        · cases hfv : x.env.findV x.st x.c with
          | none =>
            rw [hfv] at hfind
            exfalso
            have h0 := hfind.1
            have h1 : (s''.regs.rax.toBitVec == 0#64) = false := by assumption
            rw [h0] at h1; simp at h1
          | some c =>
            rw [hfv] at hfind
            obtain ⟨ovl, o, hax, hdx', hcrec⟩ := crec_split hfind
            obtain ⟨hcl, hcb0, hcbL⟩ := cgeom hrep ovl
            have hco := hcrec.1
            have hax' : s''.regs.rax.toBitVec.toNat = (cB x.e ovl).toNat + 8 * o := by
              rw [hax]; exact crec_addr hcbL (by omega)
            have hLacc := cacc hEacc ovl
            rw [env_eq _ x.e ovl]
            xrun hk
            all_goals first
              | (xend; exact rba_exh GiveUp.exhausted rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ (by absorb hm))
              | skip
            rename_i hk6 _ hcx0
            have i0 : (s''.regs.rax.toBitVec - cB x.e ovl).toNat / 8 = o := by
              rw [off_eq0 hax' (by omega)]; omega
            have i32 : (s''.regs.rax.toBitVec + 32#64 - cB x.e ovl).toNat / 8 = o + 4 := by
              rw [off_eq (c := 32) hax' (by omega)]; omega
            have i36 : (s''.regs.rax.toBitVec + 36#64 - cB x.e ovl).toNat / 8 = o + 4 := by
              rw [off_eq (c := 36) hax' (by omega)]; omega
            have i36m : (s''.regs.rax.toBitVec + 36#64 - cB x.e ovl).toNat % 8 = 4 := by
              rw [off_eq (c := 36) hax' (by omega)]; omega
            rw [i0] at hk6
            rw [i32] at hcx0
            rw [i32, i36, i36m]
            have hk6' : fld ((cW x.e ovl).getD o 0) 0 8 = 6 := sw8_k (by decide) hk6
            obtain ⟨cv, mI, rP, isK, rules, rfl⟩ := crec_kind6 hcrec hk6'
            obtain ⟨-, -, -, -, hK⟩ := id hcrec
            obtain ⟨-, -, -, -, hlen, hrules⟩ := hK
            have hlen' : fld ((cW x.e ovl).getD (o + 4) 0#64) 0 32 = rules.length := hlen
            have hpos : 0 < rules.length := by
              have := ConLecheX86.Prove.Env.TblWord.sw32_ne hcx0; omega
            have hr0 : fld ((cW x.e ovl).getD (o + 4) 0#64) 32 32 + 2 * 0 + 2 ≤ cL x.e ovl := (hrules 0 hpos).1
            xcut (.scan f' ovl o 0)
            · refine ⟨⟨rfl, zext_toNat hdi hc32, zext_toNat hsi hcj32, zext_toNat hdx hus32, rfl, rfl, rfl, rfl,
                ⟨rfl, rfl, rfl, rfl⟩, hF, hf', hz, hax', hdx'⟩, cv, mI, rP, isK, rules, ⟨hfv, hcrec⟩, hpos, ?_, ?_, ?_⟩
              · show (BitVec.setWidth 64 (BitVec.setWidth 32 ((cW x.e ovl).getD (o + 4) 0#64))).toNat = _
                rw [ConLecheX86.Prove.Env.TblWord.sw_low, hlen']; rfl
              · exact rules_addr hdx' hcbL (by omega)
              · intro r hr; simp at hr
            · rw [ConLecheX86.Prove.F5c.ILPTop.pushed3_eq, mcells_eq]
              xsep hm
    ·
      have hnz : ruleRead x.rt x.c x.cj x.us ≠ 0 := by
        rw [← hrr]; exact sw32_nz (by omega) (by assumption)
      xend
      refine rba_ret2 x.st x.img x.vi x.ws x.gen x.f x.rt s.regs.r12.toBitVec s.regs.rbp.toBitVec
        s.regs.rbx.toBitVec hfit32 rfl ?_ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ ?_ ?_
      · rfl
      · refine ⟨Nat.le_refl _, hwl, hsl, ?_⟩
        rw [if_pos hnz]
        exact ⟨hrr, rfl, rfl, rfl, rfl⟩
      · xsep hm

set_option maxHeartbeats 4000000 in
theorem r_scan {V : Tables2} {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Kept.RBACode.code k) (x : RbaArgs V) (R : SepProp) (ra : Int64)
    (t : MachineData) (f : Nat) (ovl : Bool) (o i : Nat) :
    (cuts V x R ra t).Region ((rbaC V).Outcome 0 x R ra t) (.scan f ovl o i) := by
  xenter hk
  obtain ⟨⟨hsp, hbx, hbp, h12, h13, h14, h15, hdf, hkept, hF, hf, hz, hax, hdx⟩, cv, mI, rP, isK, rules,
    ⟨hfv, hcrec⟩, hi, hcx, hsi, htake⟩ := hpre
  obtain ⟨hdft, ⟨hP, hdi, hsi0, hdx0, hfit⟩, ⟨hacc, hvacc, hEacc, hwacc, hracc, harea⟩, hal⟩ := id hF
  obtain ⟨hok, hvok, hrep, ⟨vc, hc⟩, ⟨vcj, hcj⟩, hus, hf64, hdec, hwl, hwb, hsl, hdok⟩ := id hP
  obtain ⟨hcl, hcb0, hcbL⟩ := cgeom hrep ovl
  have hLacc := cacc hEacc ovl
  have hco := hcrec.1
  obtain ⟨-, -, -, -, hK⟩ := id hcrec
  obtain ⟨-, -, hmI, hrP, hlen, hrules⟩ := hK
  have hlen' : fld ((cW x.e ovl).getD (o + 4) 0#64) 0 32 = rules.length := hlen
  have hrule := hrules i hi
  obtain ⟨hr2, hctor, hnf, hrhs, -⟩ := id hrule
  have hr2' : fld ((cW x.e ovl).getD (o + 4) 0#64) 32 32 + 2 * i + 2 ≤ cL x.e ovl := hr2
  have hsi' : s.regs.rsi.toBitVec.toNat =
      (cB x.e ovl).toNat + 8 * (fld ((cW x.e ovl).getD (o + 4) 0#64) 32 32 + 2 * i) := hsi
  have hctor' : fld ((cW x.e ovl).getD (fld ((cW x.e ovl).getD (o + 4) 0#64) 32 32 + 2 * i) 0#64) 0 32 =
      rules[i].ctor := hctor
  have hnf' : fld ((cW x.e ovl).getD (fld ((cW x.e ovl).getD (o + 4) 0#64) 32 32 + 2 * i) 0#64) 32 32 =
      rules[i].nfields := hnf
  have hrhs' : fld ((cW x.e ovl).getD (fld ((cW x.e ovl).getD (o + 4) 0#64) 32 32 + 2 * i + 1) 0#64) 0 32 =
      rules[i].rhs := hrhs
  have hrP' : fld ((cW x.e ovl).getD (o + 3) 0#64) 32 32 = rP := hrP
  have hlen32 : rules.length < 2 ^ 32 := by rw [← hlen']; exact fld32_lt _ 0
  have j0 : (s.regs.rsi.toBitVec - cB x.e ovl).toNat / 8 = fld ((cW x.e ovl).getD (o + 4) 0#64) 32 32 + 2 * i := by
    rw [off_eq0 hsi' (by omega)]; omega
  have j4 : (s.regs.rsi.toBitVec + 4#64 - cB x.e ovl).toNat / 8 =
      fld ((cW x.e ovl).getD (o + 4) 0#64) 32 32 + 2 * i := by
    rw [off_eq (c := 4) hsi' (by omega)]; omega
  have j4m : (s.regs.rsi.toBitVec + 4#64 - cB x.e ovl).toNat % 8 = 4 := by
    rw [off_eq (c := 4) hsi' (by omega)]; omega
  have j8 : (s.regs.rsi.toBitVec + 8#64 - cB x.e ovl).toNat / 8 =
      fld ((cW x.e ovl).getD (o + 4) 0#64) 32 32 + 2 * i + 1 := by
    rw [off_eq (c := 8) hsi' (by omega)]; omega
  have a28 : (s.regs.rax.toBitVec + 28#64 - cB x.e ovl).toNat / 8 = o + 3 := by
    rw [off_eq (c := 28) hax (by omega)]; omega
  have a28m : (s.regs.rax.toBitVec + 28#64 - cB x.e ovl).toNat % 8 = 4 := by
    rw [off_eq (c := 28) hax (by omega)]; omega
  have hcj32 := node_lt hok hcj
  rw [ConLecheX86.Prove.F5c.ILPTop.pushed3_eq, mcells_eq]
  xrun hk
  all_goals simp only [j0, j4, j4m, j8, a28, a28m] at *
  ·
    rename_i hc1 hne
    have hne' := cmp32_ne hctor' hbp hcj32 hne
    have h1 := ne1_32 hcx (by omega) hc1
    have hr2n : fld ((cW x.e ovl).getD (o + 4) 0#64) 32 32 + 2 * (i + 1) + 2 ≤ cL x.e ovl :=
      (hrules (i + 1) (by omega)).1
    xcut (.scan f ovl o (i + 1))
    · refine ⟨⟨hsp, hbx, hbp, h12, h13, h14, h15, hdf, hkept, hF, hf, hz, hax, hdx⟩, cv, mI, rP, isK, rules,
        ⟨hfv, hcrec⟩, by omega, ?_, ?_, take_succ_ne hi htake hne'⟩
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec - 1#32)).toNat = _
        rw [dec32 hcx (by omega) (by omega)]; omega
      · show (s.regs.rsi.toBitVec + 16#64).toNat = _
        rw [BitVec.toNat_add, hsi']; simp only [BitVec.toNat_ofNat]; omega
    · exact hm
    all_goals omega
  ·
    xend
    exact rba_exh GiveUp.exhausted h14 h15 hdf hkept (by absorb hm)
  ·
    rename_i _ heq h0
    have hc' := cmp32_eq hctor' hbp hcj32 heq
    have hn0 := sum_zero (add_hi _ _) h0
    xcut (.walked f ovl o rules[i].rhs)
    · refine ⟨⟨hsp, hbx, hbp, h12, h13, h14, h15, hdf, hkept, hF, hf, hz, hax, hdx⟩, cv, mI, rP, isK, rules,
        rules[i], ⟨hfv, hcrec⟩, find_at hi htake hc', ?_, ?_, ?_⟩
      · rw [hrP', hnf'] at hn0
        rw [show rP + rules[i].nfields = 0 by omega]; rfl
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 _)).toNat = _
        rw [ConLecheX86.Prove.Env.TblWord.sw_low, hrhs']
      · exact hdec _ hfv _ ⟨cv, mI, rP, isK, rules, rfl, List.getElem_mem hi⟩
    · exact hm
    all_goals omega
  ·
    rename_i _ heq h0
    have hc' := cmp32_eq hctor' hbp hcj32 heq
    have hn0 := sum_nz (add_hi _ _) h0
    rw [hrP', hnf'] at hn0
    have := fld32_lt ((cW x.e ovl).getD (o + 3) 0#64) 32
    have hnf32 := fld32_lt ((cW x.e ovl).getD (fld ((cW x.e ovl).getD (o + 4) 0#64) 32 32 + 2 * i) 0#64) 32
    rw [hnf'] at hnf32
    have hrP32 := fld32_lt ((cW x.e ovl).getD (o + 3) 0#64) 32
    rw [hrP'] at hrP32
    xcut (.lam f ovl o (rP + rules[i].nfields) rules[i].rhs)
    · refine ⟨⟨hsp, hbx, hbp, h12, h13, h14, h15, hdf, hkept, hF, hf, hz, hax, hdx⟩, cv, mI, rP, isK, rules,
        rules[i], ⟨hfv, hcrec⟩, find_at hi htake hc', by omega, ?_, ?_, ?_, ?_, rfl⟩
      · have := fld32_lt ((cW x.e ovl).getD (o + 3) 0#64) 32
        have := fld32_lt ((cW x.e ovl).getD (fld ((cW x.e ovl).getD (o + 4) 0#64) 32 32 + 2 * i) 0#64) 32
        omega
      · have e := add_hi ((cW x.e ovl).getD (o + 3) 0#64)
          ((cW x.e ovl).getD (fld ((cW x.e ovl).getD (o + 4) 0#64) 32 32 + 2 * i) 0#64)
        rw [hrP', hnf'] at e
        exact e
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 _)).toNat = _
        rw [ConLecheX86.Prove.Env.TblWord.sw_low, hrhs']
      · exact hdec _ hfv _ ⟨cv, mI, rP, isK, rules, rfl, List.getElem_mem hi⟩
    · exact hm
    all_goals omega

omit [XHost] in
theorem fld_hdr8 (us : List (BitVec 32)) (j : Nat) :
    ConLecheX86.Prove.Store.fld (hdrAt us j) 0 8 = (BitVec.setWidth 8 (us.getD j 0#32)).toNat := by
  simp only [ConLecheX86.Prove.Store.fld, hdrAt, BitVec.toNat_setWidth, Nat.pow_zero, Nat.div_one]
  have := (us.getD j 0#32).isLt
  show (us.getD j 0#32).toNat % 2 ^ 64 % 2 ^ 8 = (us.getD j 0#32).toNat % 2 ^ 8
  omega

omit [XHost] in
theorem tag8_eq {us : List (BitVec 32)} {j k : Nat} (hk : k < 256)
    (h : BitVec.setWidth 8 (us.getD j 0#32) = BitVec.ofNat 8 k) : ConLecheX86.Prove.Store.fld (hdrAt us j) 0 8 = k := by
  rw [fld_hdr8, h, BitVec.toNat_ofNat]; omega

omit [XHost] in
theorem tag8_ne {us : List (BitVec 32)} {j k : Nat} (hk : k < 256)
    (h : (BitVec.setWidth 8 (us.getD j 0#32) == BitVec.ofNat 8 k) = false) :
    ConLecheX86.Prove.Store.fld (hdrAt us j) 0 8 ≠ k := by
  intro he
  rw [fld_hdr8] at he
  have e : BitVec.setWidth 8 (us.getD j 0#32) = BitVec.ofNat 8 k := by
    apply BitVec.eq_of_toNat_eq; rw [he, BitVec.toNat_ofNat]; omega
  rw [e] at h; simp at h

set_option maxHeartbeats 4000000 in
theorem r_lam {V : Tables2} {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Kept.RBACode.code k) (x : RbaArgs V) (R : SepProp) (ra : Int64)
    (t : MachineData) (f : Nat) (ovl : Bool) (o n h : Nat) :
    (cuts V x R ra t).Region ((rbaC V).Outcome 0 x R ra t) (.lam f ovl o n h) := by
  xenter hk
  obtain ⟨⟨hsp, hbx, hbp, h12, h13, h14, h15, hdf, hkept, hF, hf, hz, hax, hdx⟩, cv, mI, rP, isK, rules, rl,
    hrec, hfind, hn0, hn33, hr8, hcx, hdh, hlb⟩ := hpre
  obtain ⟨hdft, ⟨hP, hdi, hsi0, hdx0, hfit⟩, ⟨hacc, hvacc, hEacc, hwacc, hracc, harea⟩, hal⟩ := id hF
  obtain ⟨hok, hvok, hrep, ⟨vc, hc⟩, ⟨vcj, hcj⟩, hus, hf64, hdec, hwl, hwb, hsl, hdok⟩ := id hP
  obtain ⟨hwS, hwB, -, -, -⟩ := id hacc
  have hw3 := enode_words hok hdh
  have hh32 := (MkApp.kid_facts2 hok hdh).2
  rw [ConLecheX86.Prove.F5c.ILPTop.pushed3_eq, mcells_eq]
  rw [← h15] at hwB ⊢
  simp only [StoreCells2]
  have hcl : s.regs.rcx.toBitVec.toNat + 2 < x.img.us.length := by rw [hcx]; omega
  have hcl0 : s.regs.rcx.toBitVec.toNat < x.img.us.length := by rw [hcx]; omega
  xrun hk
  ·
    rename_i h6
    rw [hcx] at h6
    have h6' := tag8_ne (by decide) h6
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    xcut (.walked f ovl o h)
    · refine ⟨⟨hsp, hbx, hbp, h12, h13, h14, h15, hdf, hkept, hF, hf, hz, hax, hdx⟩, cv, mI, rP, isK, rules, rl,
        hrec, hfind, ?_, hcx, hdh⟩
      rw [hlb]; exact lamBody_stop hok hdh h6' n'
    · rw [h15] at hm; exact hm
    all_goals omega
  ·
    rename_i h6 h1
    rw [hcx] at h6
    obtain ⟨ty, b, hv, hb, hdb⟩ := lam_of_tag hok hdh (tag8_eq (by decide) h6)
    have hne1 := ne1_64 hr8 h1
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    xcut (.lam f ovl o n' b)
    · refine ⟨⟨hsp, hbx, hbp, h12, h13, h14, h15, hdf, hkept, hF, hf, hz, hax, hdx⟩, cv, mI, rP, isK, rules, rl,
        hrec, hfind, by omega, by omega, ?_, ?_, hdb, ?_⟩
      · show (s.regs.r8.toBitVec - 1#64).toNat = n'
        rw [dec64 hr8 (by omega)]; omega
      · show (BitVec.setWidth 64 (x.img.us.getD (s.regs.rcx.toBitVec.toNat + 2) 0#32)).toNat = b
        rw [BitVec.toNat_setWidth, hcx]; omega
      · rw [hlb, lamBody_step hv]
    · rw [h15] at hm; exact hm
    all_goals omega
  ·
    rename_i h6 h1
    rw [hcx] at h6
    obtain ⟨ty, b, hv, hb, hdb⟩ := lam_of_tag hok hdh (tag8_eq (by decide) h6)
    have he1 := eq1_64 hr8 h1
    subst he1
    xcut (.walked f ovl o b)
    · refine ⟨⟨hsp, hbx, hbp, h12, h13, h14, h15, hdf, hkept, hF, hf, hz, hax, hdx⟩, cv, mI, rP, isK, rules, rl,
        hrec, hfind, ?_, ?_, hdb⟩
      · rw [hlb, lamBody_step hv]; rfl
      · show (BitVec.setWidth 64 (x.img.us.getD (s.regs.rcx.toBitVec.toNat + 2) 0#32)).toNat = b
        rw [BitVec.toNat_setWidth, hcx]; omega
    · rw [h15] at hm; exact hm
    all_goals omega

theorem ilp_pre (V : Tables2) (x : ConLecheX86.F2.Prove.F5c.LPArgs V) (t : MachineData) :
    (ConLecheX86.F2.Prove.F5c.ilpC V).pre x t = ConLecheX86.F2.Prove.F5c.LPMem x t.regs.r15.toBitVec t.regs.r14.toBitVec
      t.regs.rsp.toBitVec x.img x.vi x.gen x.ws := rfl

theorem lpMem_eq {V : Tables2} (x : ConLecheX86.F2.Prove.F5c.LPArgs V) (B S r : BitVec 64) (img : StoreImg2)
    (vi : V.Img) (g : BitVec 32) (ws : List (BitVec 64)) :
    ConLecheX86.F2.Prove.F5c.LPMem x B S r img vi g ws = (StoreCells2 B S img ∗ V.cells S vi ∗ x.L.cells ∗
      LimitCell S x.lim ∗ WalkCells S g x.wbase ws ∗ StackCells x.lo r) := rfl

def ilpOwn {V : Tables2} (x : ConLecheX86.F2.Prove.F5c.LPArgs V) (_ : MachineData) : SepProp :=
  (x.L.xb ↦₆₄* x.L.xws) ∗ (x.L.ks.own ∗ x.L.vs.own)

/-- What the call gets of it: the same cells, read-only (`LPLists.cells`). -/
def ilpLent {V : Tables2} (x : ConLecheX86.F2.Prove.F5c.LPArgs V) (_ : MachineData) : SepProp :=
  x.L.cells

/-- The rest of `ilpC`'s pre. -/
def ilpQ {V : Tables2} (x : ConLecheX86.F2.Prove.F5c.LPArgs V) (t : MachineData) : SepProp :=
  StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ V.cells t.regs.r14.toBitVec x.vi ∗
    LimitCell t.regs.r14.toBitVec x.lim ∗ WalkCells t.regs.r14.toBitVec x.gen x.wbase x.ws ∗
    StackCells x.lo t.regs.rsp.toBitVec

/-- What the caller keeps of `ilpC`'s post: all of it but the lent words. -/
def ilpQ' {V : Tables2} (x : ConLecheX86.F2.Prove.F5c.LPArgs V) (t s : MachineData) : SepProp :=
  ∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img, ∃∗ gen' : BitVec 32, ∃∗ ws' : List (BitVec 64),
    ⌜instLPWTF2 memoAlways x.st x.L.ksL x.L.vsL t.regs.rcx.toBitVec.toNat = some (s.regs.rax.toBitVec.toNat, st') ∧
      StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc t.regs.r14.toBitVec vi' ∧ StoreStep2 x.st st' x.img img' ∧
      ws'.length = aWords ∧ StampsLe gen' ws'⌝ ∗
    (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ V.cells t.regs.r14.toBitVec vi' ∗
      LimitCell t.regs.r14.toBitVec x.lim ∗ WalkCells t.regs.r14.toBitVec gen' x.wbase ws' ∗
      StackCells x.lo t.regs.rsp.toBitVec)

omit [XHost] in
theorem hot_noRO' (S o0 o1 o2 o3 o4 : BitVec 64) (t : HotImg) :
    SepProp.NoRO (HotCells S o0 o1 o2 o3 o4 t) := by
  have hw : ∀ (a : BitVec 64) (vs : List (BitVec 32)),
      SepProp.NoRO (ConLecheX86.Prove.Store.pointsToWords32 a vs) := by
    intro a vs
    induction vs generalizing a with
    | nil => exact SepProp.NoRO.emp
    | cons v vs ih => exact SepProp.NoRO.sepConj (SepProp.NoRO.pointsTo32 _ _) (ih _)
  unfold HotCells
  repeat (first | exact hw _ _ | refine SepProp.NoRO.sepConj (SepProp.NoRO.pointsTo64 _ _) ?_)

omit [XHost] in
theorem store_noRO' (B S : BitVec 64) (img : StoreImg2) : SepProp.NoRO (StoreCells2 B S img) := by
  have hw : ∀ (a : BitVec 64) (vs : List (BitVec 32)), SepProp.NoRO (X86WP.Heap.pointsToWords32 a vs) := by
    intro a vs
    induction vs generalizing a with
    | nil => exact SepProp.NoRO.emp
    | cons v vs ih => exact SepProp.NoRO.sepConj (SepProp.NoRO.pointsTo32 _ _) (ih _)
  unfold StoreCells2 HotCellsLam2 HotCellsPi2 HotCellsApp2
  refine SepProp.NoRO.sepConj (hw _ _) ?_
  refine SepProp.NoRO.sepConj (SepProp.NoRO.pointsTo64 _ _) ?_
  refine SepProp.NoRO.sepConj (SepProp.NoRO.pointsTo64 _ _) ?_
  refine SepProp.NoRO.sepConj (SepProp.NoRO.pointsTo64 _ _) ?_
  refine SepProp.NoRO.sepConj ?_ (((hot_noRO' _ _ _ _ _ _ _).sepConj ((SepProp.NoRO.pointsTo64 _ _).sepConj (SepProp.NoRO.pointsTo64 _ _))).sepConj ((hot_noRO' _ _ _ _ _ _ _).sepConj ((SepProp.NoRO.pointsTo64 _ _).sepConj (SepProp.NoRO.pointsTo64 _ _))))
  exact (hot_noRO' _ _ _ _ _ _ _).sepConj ((SepProp.NoRO.pointsTo64 _ _).sepConj
    ((SepProp.NoRO.pointsTo64 _ _).sepConj (SepProp.NoRO.pointsTo32 _ _)))

omit [XHost] in
theorem ilp_rest_noRO {V : Tables2} (B S lo r wb : BitVec 64) (img : StoreImg2) (vi : V.Img) (lim : BitVec 64)
    (g : BitVec 32) (ws : List (BitVec 64)) :
    SepProp.NoRO (StoreCells2 B S img ∗ V.cells S vi ∗ LimitCell S lim ∗ WalkCells S g wb ws ∗ StackCells lo r) :=
  (store_noRO' _ _ _).sepConj ((V.noro _ _).sepConj ((SepProp.NoRO.pointsTo64 _ _).sepConj
    (((SepProp.NoRO.pointsTo32 _ _).sepConj ((SepProp.NoRO.pointsTo64 _ _).sepConj
      (SepProp.NoRO.pointsToWords64 _ _))).sepConj (SepProp.NoRO.memRegion _ _))))

theorem ilp_hpre (V : Tables2) (x : ConLecheX86.F2.Prove.F5c.LPArgs V) (t : MachineData) :
    ilpLent x t ∗ ilpQ x t ⊢ (ConLecheX86.F2.Prove.F5c.ilpC V).pre x t := by
  rw [ilp_pre, lpMem_eq]
  unfold ilpLent ilpQ
  rw [sepConj_left_comm x.L.cells, sepConj_left_comm x.L.cells]
  exact entails_refl _

theorem ilp_hpost (V : Tables2) (x : ConLecheX86.F2.Prove.F5c.LPArgs V) (t s : MachineData) :
    (ConLecheX86.F2.Prove.F5c.ilpC V).post x t s ⊢ ilpQ' x t s ∗ anyHeap := by
  simp only [ConLecheX86.F2.Prove.F5c.ilpC, ilpQ']
  refine Lend.post_sepExists fun st' => Lend.post_sepExists fun img' => Lend.post_sepExists fun vi' =>
    Lend.post_sepExists fun gen' => Lend.post_sepExists fun ws' => ?_
  refine pure_elim (fun hφ => ?_)
  rw [lpMem_eq, sepConj_left_comm (V.cells _ _) x.L.cells,
    sepConj_left_comm (StoreCells2 _ _ _) x.L.cells, sepConj_comm x.L.cells]
  exact sepConj_mono (pure_intro hφ) (entails_anyHeap _)

theorem ilp_hnoro (V : Tables2) (x : ConLecheX86.F2.Prove.F5c.LPArgs V) (t s : MachineData) :
    SepProp.NoRO (ilpQ' x t s) :=
  SepProp.NoRO.sepExists fun _ => SepProp.NoRO.sepExists fun _ => SepProp.NoRO.sepExists fun _ =>
    SepProp.NoRO.sepExists fun _ => SepProp.NoRO.sepExists fun _ =>
      SepProp.NoRO.sepConj (SepProp.NoRO.pure _) (ilp_rest_noRO _ _ _ _ _ _ _ _ _ _)

theorem ilp_lend {V : Tables2} (h : (ConLecheX86.F2.Prove.F5c.ilpC V).Meets 0 (Kraken.Labels.label! "inst_lparams")) :
    (X86WP.Heap.lendC (ConLecheX86.F2.Prove.F5c.ilpC V) ilpOwn ilpQ ilpQ').Meets 0
      (Kraken.Labels.label! "inst_lparams") :=
  X86WP.Heap.meets_lend h ilpOwn ilpLent ilpQ ilpQ' (fun x _ => ConLecheX86.Prove.F5c.LPLend.lends_lists x.L) (ilp_hpre V)
    (ilp_hpost V) (ilp_hnoro V)

/-- The first `∃` of a lent call's post, with the owned words beside it. -/
theorem wpS_lend_open {α : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A O F : SepProp} {P : α → SepProp}
    (h : ∀ a, wpS p Q E s (Satisfies (A ∗ (P a ∗ (O ∗ F))))) :
    wpS p Q E s (Satisfies (A ∗ ((O ∗ (∃∗ a, P a)) ∗ F))) := by
  rw [sepConj_comm O, sepConj_assoc]
  exact ConLecheX86.Prove.F5c.ILPTop.wpS_open1 h

theorem put_pre (x : PArgs) (t : MachineData) :
    rulePutC.pre x t = (DCells t.regs.r14.toBitVec 904#64 608#64 616#64 x.tab ∗
      X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.au) :=
  rfl

theorem put_post (x : PArgs) (t s : MachineData) :
    rulePutC.post x t s = (DCells t.regs.r14.toBitVec 904#64 608#64 616#64 (ConLecheX86.F2.Prove.Kept.ruleNew x) ∗
      X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.au) := rfl

def lpA {V : Tables2} (x : RbaArgs V) (ovl : Bool) (o : Nat) (cv : CValH) (usL : List Handle) :
    ConLecheX86.F2.Prove.F5c.LPArgs V where
  st := x.st
  img := x.img
  vi := x.vi
  L := { xb := cB x.e ovl, xws := cW x.e ovl,
         ks := .ext (2 * fld ((cW x.e ovl).getD (o + 1) 0#64) 32 32 + 1), vs := .arena (x.us + 4),
         ksL := cv.lps, vsL := usL }
  n := min cv.lps.length usL.length
  ws := x.ws
  wbase := x.wbase
  gen := x.gen
  lim := x.lim
  lo := x.lo

set_option maxHeartbeats 20000000 in
theorem r_m_of {V : Tables2} {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Kept.RBACode.code k) (cal : RbaCallees V) (hbnd : ILPBnd)
    (x : RbaArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (f : Nat) (ovl : Bool) (o b : Nat) :
    (cuts V x R ra t).Region ((rbaC V).Outcome 0 x R ra t) (.m f ovl o b) := by
  xenter hk
  obtain ⟨hsp, hbx, hbp, h12, h13, h14, h15, hdf, hkept, hF, hf, hz, cv, mI, rP, isK, rules, rl, usL, hrec,
    hfind, hlb, hcx, hdb, hvl, hdi', hsi', hdx'⟩ := hpre
  obtain ⟨hdft, ⟨hP, hdi, hsi0, hdx0, hfit⟩, ⟨hacc, hvacc, hEacc, hwacc, hracc, harea⟩, hal⟩ := id hF
  obtain ⟨hok, hvok, hrep, ⟨vc, hc⟩, ⟨vcj, hcj⟩, hus, hf64, hdec, hwl, hwb, hsl, hdok⟩ := id hP
  obtain ⟨hwS, hwB, -, -, -⟩ := id hacc
  obtain ⟨hcl, hcb0, hcbL⟩ := cgeom hrep ovl
  have hLacc := cacc hEacc ovl
  obtain ⟨hcnt0, hlpsb, hoffl, hlpsh, ho6⟩ := crec_lps hrec.2 hcl
  obtain ⟨hcnt, hul32, husb, hustop, hush, hulv⟩ := ls_facts hok hvl
  have hc32 := node_lt hok hc
  have hcj32 := node_lt hok hcj
  have hus32 := node_lt hok (ConLecheX86.Link.node?_of_viewLs hvl)
  obtain ⟨vb, hvb⟩ := live_of_decodeE hdb
  have hb32 := (handle_bounds hok.wf hvb).2
  have hfit32 : x.lo.toNat + 32 ≤ t.regs.rsp.toBitVec.toNat := by have := hfit.2; omega
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 64) hfit.2
  have hspN : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 24 := by rw [hsp]; bv_omega
  rw [ConLecheX86.Prove.F5c.ILPTop.pushed3_eq, mcells_eq]
  xrun hk
  xcallRe (ilp_lend cal.ilp) with (lpA x ovl o cv usL)
  case room => exact 8
  case hroom => omega
  case hD => decide
  case hmem =>
    simp only [X86WP.Heap.lendC, ilpOwn, ilpQ, callEntry, Reg64s.get64, Reg64s.set64]
    dsimp only [lpA]
    simp only [ConLecheX86.Prove.F5c.ULoc.own, sepConj_emp]
    rw [h14, h15, hsp, show t.regs.rsp.toBitVec - 24#64 - 8#64 = t.regs.rsp.toBitVec - 32#64 by bv_omega,
      show t.regs.rsp.toBitVec - 24#64 - 8 = t.regs.rsp.toBitVec - 32#64 by bv_omega]
    xent
  case hal => show (s.regs.rsp.toBitVec).toNat % 16 = 0; rw [hspN]; omega
  case hdf => exact hdf
  case hargs =>
    have hf2 := hfit.2
    simp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    have hnl : min cv.lps.length usL.length ≤ cv.lps.length := Nat.min_le_left _ _
    have hnu : min cv.lps.length usL.length ≤ usL.length := Nat.min_le_right _ _
    refine ⟨⟨hok, hvok, ⟨rfl, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩, hwl, hwb, hsl⟩, ⟨hdi', ?_, hdx'⟩, ?_, ?_, ?_⟩
    · show 2 * fld ((cW x.e ovl).getD (o + 1) 0#64) 32 32 + 1 + min cv.lps.length usL.length ≤
        2 * (cW x.e ovl).length
      have : 2 * fld ((cW x.e ovl).getD (o + 1) 0#64) 32 32 + 1 + cv.lps.length ≤ 2 * (cW x.e ovl).length :=
        hlpsb
      omega
    · intro i hi; exact hlpsh i (Nat.lt_of_lt_of_le hi hnl)
    · show x.us + 4 + min cv.lps.length usL.length ≤ x.img.top
      omega
    · intro i hi; exact hush i (Nat.lt_of_lt_of_le hi hnu)
    · intro v hv; exact hulv v (List.mem_of_mem_take hv)
    · show (cB x.e ovl).toNat + 8 * (cW x.e ovl).length ≤ 2 ^ 64
      omega
    · show s.regs.rsi.toBitVec = s.regs.r15.toBitVec + _
      rw [hsi', h15]
    · rw [hcx]; exact hb32
    · rw [hcx]; exact Option.isSome_iff_exists.mp hdb
    · refine ⟨hfit.1, ?_⟩
      show x.lo.toNat + 32 ≤ (s.regs.rsp.toBitVec - 8).toNat
      rw [hsp]; bv_omega
  case hacc =>
    simp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨?_, ?_, (by unfold ConLecheX86.Prove.F5c.LPLists.acc; exact ⟨RdOK.of_wr hLacc, True.intro, True.intro⟩),
      hwacc, ?_⟩
    · show StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img
      rw [h14, h15]; exact hacc
    · show V.acc s.regs.r14.toBitVec x.vi
      rw [h14]; exact hvacc
    · show StackArea x.lo (s.regs.rsp.toBitVec - 8)
      rw [show s.regs.rsp.toBitVec - 8 = t.regs.rsp.toBitVec - BitVec.ofNat 64 32 by rw [hsp]; bv_omega]
      exact harea.below hfit32
  case hstk =>
    simp only [Reg64s.get64]
    refine ⟨hsr.within ?_, hsw.within ?_⟩ <;> bv_omega
  case hend =>
    intro ra' a' s'' hends hm'
    obtain ⟨hg, h14', h15', hdf', hk'⟩ := hends
    refine Runs.done (Or.inl (rba_exh hg (h14'.trans h14) (h15'.trans h15) hdf' (kept_trans hkept hk') ?_))
    absorb hm'
  case hret =>
    intro s' hres2
    simp only [X86WP.Heap.lendC, ilpOwn, ilpQ']
    refine wpS_lend_open fun st' => ConLecheX86.Prove.F5c.ILPTop.wpS_open1 fun img' =>
      ConLecheX86.Prove.F5c.ILPTop.wpS_open1 fun vi' => ConLecheX86.Prove.F5c.ILPTop.wpS_open1 fun gen' =>
      ConLecheX86.Prove.F5c.ILPTop.wpS_open1 fun ws' => ConLecheX86.Prove.F5c.ILPTop.wpS_pure1 fun hP' => ?_
    dsimp only [afterCall, callEntry, Reg64s.get64, Reg64s.set64, lpA] at hP' ⊢
    simp only [ConLecheX86.Prove.F5c.ULoc.own, sepConj_emp]
    obtain ⟨hilp, hok', hvok', hvacc', hstep, hwl', hsl'⟩ := hP'
    rw [hcx] at hilp
    have hlv : ConLecheX86.Prove.F5c.LvOK cv.lps usL x.st = true :=
      List.all_eq_true.mpr fun v hv => hulv v (List.mem_of_mem_take hv)
    have hr := hbnd hok.wf2 hlv hdb hilp
    xrun hk
    have hr32 := hr.2
    xcallRe cal.put with (⟨x.rt, img'.us, x.c, x.cj, x.us, s'.regs.rax.toBitVec.toNat⟩ : PArgs)
    case room => exact 8
    case hroom => omega
    case hD => decide
    case hmem =>
      rw [put_pre]
      simp only [callEntry, Reg64s.get64, Reg64s.set64, StoreCells2, h14, h15]
      xent
    case hal => show (s.regs.rsp.toBitVec).toNat % 16 = 0; rw [hspN]; omega
    case hdf => rfl
    case hargs =>
      simp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨zext_toNat hbx hc32, zext_toNat hbp hcj32, zext_toNat h12 hus32, zext_toNat rfl hr32, hc32, hcj32,
        hus32, hr32, hdok, ?_, ?_⟩
      · show x.c + 4 < img'.us.length
        rw [hstep.1.len]; exact nw_lt hok hc
      · show img'.us.length ≤ 2 ^ 32
        rw [hok'.arena.len]; exact hok'.wf2.cap_le
    case hacc =>
      simp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨?_, hracc, ?_⟩
      · show RdOK s.regs.r14.toBitVec 4096
        rw [h14]; exact RdOK.of_wr hwS
      · show RdOK s.regs.r15.toBitVec (4 * img'.us.length)
        rw [hstep.1.len, h15]; exact RdOK.of_wr hwB
    case hstk =>
      simp only [Reg64s.get64]
      refine ⟨hsr.within ?_, hsw.within ?_⟩ <;> bv_omega
    case hend => intro _ _ _ h; exact h.elim
    case hret =>
      intro s2 hres3
      rw [put_post]
      xrun hk
      xend
      have e0 : (s.regs.rsp.toBitVec + 24#64 - t.regs.rsp.toBitVec).toNat = 0 := by rw [hsp]; bv_omega
      have e1 : (s.regs.rsp.toBitVec + 16#64 - (t.regs.rsp.toBitVec - 8#64)).toNat = 0 := by rw [hsp]; bv_omega
      have e2 : (s.regs.rsp.toBitVec + 8#64 - (t.regs.rsp.toBitVec - 16#64)).toNat = 0 := by rw [hsp]; bv_omega
      have e3 : (s.regs.rsp.toBitVec - (t.regs.rsp.toBitVec - 24#64)).toNat = 0 := by rw [hsp]; bv_omega
      simp only [e0, e1, e2, e3, Nat.mul_zero, BitVec.ushiftRight_zero, Int64.ofBitVec_toBitVec]
      have hrax : (BitVec.setWidth 64 (BitVec.setWidth 32 s'.regs.rax.toBitVec)).toNat =
          s'.regs.rax.toBitVec.toNat := zext_toNat rfl hr32
      refine rba_ret2 st' img' vi' ws' gen' f
        (ConLecheX86.F2.Prove.Kept.ruleNew ⟨x.rt, img'.us, x.c, x.cj, x.us, s'.regs.rax.toBitVec.toNat⟩)
        t.regs.r12.toBitVec t.regs.rbp.toBitVec t.regs.rbx.toBitVec hfit32 ?_ rfl ⟨rfl, rfl, rfl, h13, h14, h15⟩
        hkept ?_ ?_
      · show s.regs.rsp.toBitVec + 32#64 = t.regs.rsp.toBitVec + 8#64
        rw [hsp]; bv_omega
      · refine ⟨hf, hwl', hsl', ?_⟩
        rw [if_neg (by rw [hz]; exact fun h => h rfl)]
        refine ⟨cv, mI, rP, isK, rules, rl, b, usL, hrec.1, hfind, hlb, hvl, ?_, ?_, ?_, hok', hvok', ?_, hstep, ?_⟩
        · show instLPWTF2 memoAlways x.st cv.lps usL b =
            some ((BitVec.setWidth 64 (BitVec.setWidth 32 s'.regs.rax.toBitVec)).toNat, st')
          rw [hrax]; exact hilp
        · show 0 < (BitVec.setWidth 64 (BitVec.setWidth 32 s'.regs.rax.toBitVec)).toNat
          rw [hrax]; exact hr.1
        · show (BitVec.setWidth 64 (BitVec.setWidth 32 s'.regs.rax.toBitVec)).toNat < 2 ^ 32
          rw [hrax]; exact hr32
        · rw [← h14]; exact hvacc'
        · show _ = ruleNewT x.rt img'.us x.c x.cj x.us (BitVec.setWidth 64 (BitVec.setWidth 32 s'.regs.rax.toBitVec)).toNat
          rw [hrax]; rfl
      · rw [env_eq _ x.e ovl]
        rw [hsp, show t.regs.rsp.toBitVec - 24#64 - 8#64 = t.regs.rsp.toBitVec - 32#64 by bv_omega] at hm
        simp only [StoreCells2, h14, h15] at hm ⊢
        xsep hm

omit [XHost] in
theorem lo32w (w : BitVec 64) : (BitVec.setWidth 64 (BitVec.setWidth 32 w)).toNat = fld w 0 32 := by
  simp only [BitVec.toNat_setWidth, ConLecheX86.Prove.Store.fld, Nat.pow_zero, Nat.div_one]; omega

omit [XHost] in
/-- The lps list's first cell: `b + 8 p + 4`. -/
theorem addr_lps {b : BitVec 64} {p L : Nat} (hp : p < L) (hb : b.toNat + 8 * L ≤ 2 ^ 64) :
    b + BitVec.ofNat 64 p * 8#64 + 4#64 = b + BitVec.ofNat 64 (4 * (2 * p + 1)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

set_option maxHeartbeats 20000000 in
theorem r_walked {V : Tables2} {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Kept.RBACode.code k) (x : RbaArgs V) (R : SepProp)
    (ra : Int64) (t : MachineData) (f : Nat) (ovl : Bool) (o b : Nat) :
    (cuts V x R ra t).Region ((rbaC V).Outcome 0 x R ra t) (.walked f ovl o b) := by
  xenter hk
  obtain ⟨⟨hsp, hbx, hbp, h12, h13, h14, h15, hdf, hkept, hF, hf, hz, hax, hdx⟩, cv, mI, rP, isK, rules, rl,
    hrec, hfind, hlb, hcx, hdb⟩ := hpre
  obtain ⟨hdft, ⟨hP, hdi, hsi0, hdx0, hfit⟩, ⟨hacc, hvacc, hEacc, hwacc, hracc, harea⟩, hal⟩ := id hF
  obtain ⟨hok, hvok, hrep, ⟨vc, hc⟩, ⟨vcj, hcj⟩, hus, hf64, hdec, hwl, hwb, hsl, hdok⟩ := id hP
  obtain ⟨hwS, hwB, -, -, -⟩ := id hacc
  obtain ⟨hcl, hcb0, hcbL⟩ := cgeom hrep ovl
  obtain ⟨hcnt0, hlpsb, hoffl, hlpsh, ho6⟩ := crec_lps hrec.2 hcl
  obtain ⟨usL, hvl⟩ := Option.isSome_iff_exists.mp hus
  obtain ⟨hcnt, hul32, husb, hustop, hush, hulv⟩ := ls_facts hok hvl
  have hLacc := cacc hEacc ovl
  rw [ConLecheX86.Prove.F5c.ILPTop.pushed3_eq, mcells_eq]
  xstep 4
  have i12 : (s.regs.rax.toBitVec + 12#64 - cB x.e ovl).toNat / 8 = o + 1 := by
    rw [off_eq (c := 12) hax (by omega)]; omega
  have i12m : (s.regs.rax.toBitVec + 12#64 - cB x.e ovl).toNat % 8 = 4 := by
    rw [off_eq (c := 12) hax (by omega)]; omega
  rw [i12, i12m]
  have hp32 := fld32_lt ((cW x.e ovl).getD (o + 1) 0#64) 32
  have hE : BitVec.setWidth 64 (BitVec.setWidth 32 ((cW x.e ovl).getD (o + 1) 0#64 >>> (8 * 4))) =
      BitVec.ofNat 64 (fld ((cW x.e ovl).getD (o + 1) 0#64) 32 32) := by
    apply BitVec.eq_of_toNat_eq
    rw [sw_hi4, BitVec.toNat_ofNat]; omega
  rw [hE, hdx]
  have hoffl' : fld ((cW x.e ovl).getD (o + 1) 0#64) 32 32 < (cW x.e ovl).length := hoffl
  have hlpsb' : 2 * fld ((cW x.e ovl).getD (o + 1) 0#64) 32 32 + 1 + cv.lps.length ≤ 2 * (cW x.e ovl).length :=
    hlpsb
  xstep 2
  have hR8 : BitVec.setWidth 64 (BitVec.setWidth 32 ((cW x.e ovl).getD
      (BitVec.ofNat 64 (fld ((cW x.e ovl).getD (o + 1) 0#64) 32 32)).toNat 0#64)) =
      BitVec.ofNat 64 cv.lps.length := by
    apply BitVec.eq_of_toNat_eq
    have hl64 : cv.lps.length < 2 ^ 64 := by omega
    have h0 : u32At (cW x.e ovl) (fld ((cW x.e ovl).getD (o + 1) 0#64) 32 32) 0 = cv.lps.length := hcnt0
    rw [BitVec.toNat_ofNat (ConLecheX86.Prove.Store.fld _ 32 32), Nat.mod_eq_of_lt (by omega), lo32w, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hl64]
    exact h0
  rw [hR8]
  have hul : x.us + 4 ≤ x.img.us.length := by
    have h1 := hok.top; have h2 := hok.wf2.top_le; have h3 := hok.arena.len; omega
  xatoms
  rw [← h15] at hwB ⊢
  simp only [StoreCells2]
  have hus32 := node_lt hok (ConLecheX86.Link.node?_of_viewLs hvl)
  have hcw : u64At x.img.us (s.regs.r12.toBitVec.toNat + 2) = BitVec.ofNat 64 usL.length := by
    rw [h12]; exact hcnt
  have hul3 : s.regs.r12.toBitVec.toNat + 2 + 1 < x.img.us.length := by rw [h12]; omega
  have hl64 : cv.lps.length < 2 ^ 64 := by omega
  have hu64 : usL.length < 2 ^ 64 := by omega
  xrun hk
  ·
    rename_i hbr
    rw [hcw, ← hxv4] at hbr
    simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not, Nat.mod_eq_of_lt hl64,
      Nat.mod_eq_of_lt hu64] at hbr
    xcut (.m f ovl o b)
    · refine ⟨hsp, hbx, hbp, h12, h13, h14, h15, hdf, hkept, hF, hf, hz, cv, mI, rP, isK, rules, rl, usL, hrec,
        hfind, hlb, hcx, hdb, hvl, ?_, ?_, ?_⟩
      · show xv1 = _
        rw [← hxv1]; exact addr_lps hoffl' (by omega)
      · show s.regs.r15.toBitVec + s.regs.r12.toBitVec * 4#64 + 16#64 =
          t.regs.r15.toBitVec + BitVec.ofNat 64 (4 * (x.us + 4))
        rw [h15]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, h12]
        omega
      · show (u64At x.img.us (s.regs.r12.toBitVec.toNat + 2)).toNat = min cv.lps.length usL.length
        rw [hcw, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hu64]
        omega
    · rw [h15] at hm; exact hm
  ·
    rename_i hbr
    rw [hcw, ← hxv4] at hbr
    simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq, Nat.mod_eq_of_lt hl64,
      Nat.mod_eq_of_lt hu64] at hbr
    xcut (.m f ovl o b)
    · refine ⟨hsp, hbx, hbp, h12, h13, h14, h15, hdf, hkept, hF, hf, hz, cv, mI, rP, isK, rules, rl, usL, hrec,
        hfind, hlb, hcx, hdb, hvl, ?_, ?_, ?_⟩
      · show xv1 = _
        rw [← hxv1]; exact addr_lps hoffl' (by omega)
      · show s.regs.r15.toBitVec + s.regs.r12.toBitVec * 4#64 + 16#64 =
          t.regs.r15.toBitVec + BitVec.ofNat 64 (4 * (x.us + 4))
        rw [h15]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, h12]
        omega
      · show xv4.toNat = min cv.lps.length usL.length
        rw [← hxv4, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl64]
        omega
    · rw [h15] at hm; exact hm

theorem _root_.ConLecheX86.F2.Prove.Kept.RBA.rule_body_at_meets_code_of {V : Tables2} {k : Nat}
    (hk : XInfixAt ConLecheX86.F2.Prove.Kept.RBACode.code k) (cal : RbaCallees V) (hbnd : ILPBnd) :
    (rbaC V).Meets 0 (Kraken.Labels.label! "rule_body_at") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts V x R ra t).runs_label (fun
    | .entry => r_entry hk cal x R ra t
    | .scan f ovl o i => r_scan hk x R ra t f ovl o i
    | .lam f ovl o n h => r_lam hk x R ra t f ovl o n h
    | .walked f ovl o b => r_walked hk x R ra t f ovl o b
    | .m f ovl o b => r_m_of hk cal hbnd x R ra t f ovl o b) .entry rfl ⟨rfl, hdf, hargs, hacc, hal⟩ hmem

end ConLecheX86.F2.Prove.Kept.RBA.Proof
