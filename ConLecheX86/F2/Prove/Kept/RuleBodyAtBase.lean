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
import ConLecheX86.F2.Prove.Kept.RuleBodyAtC
import ConLecheX86.F2.Prove.Kept.RuleBodyAtCode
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
    DCells t.regs.r14.toBitVec 904#64 608#64 616#64 x.rt ∗ ConLecheX86.F2.Prove.Kept.XwCells t.regs.r14.toBitVec x.xw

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
      x.gen x.ws x.rt x.xw := rfl

theorem rbaMem_eq {V : Tables2} (x : RbaArgs V) (B S r : BitVec 64) (img : StoreImg2) (vi : V.Img) (f : Nat)
    (gen : BitVec 32) (ws : List (BitVec 64)) (rt : DImg) (xw : BitVec 32 × BitVec 32) :
    RbaMem x B S r img vi f gen ws rt xw = (StoreCells2 B S img ∗ V.cells S vi ∗ EnvCells S x.e ∗ FuelCell S f ∗
      LimitCell S x.lim ∗ WalkCells S gen x.wbase ws ∗ DCells S 904#64 608#64 616#64 rt ∗ ConLecheX86.F2.Prove.Kept.XwCells S xw ∗ StackCells x.lo r) := rfl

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
  lia

theorem ls_node {st : Store} {us : Handle} (h : (st.viewLs? us).isSome) : ∃ l, st.node? us = some (.ls l) := by
  unfold Store.viewLs? at h
  split at h
  · rename_i l hl; exact ⟨l, hl⟩
  · cases h

theorem spFind_lt (t : DImg) (k : BitVec 64) (cj : Nat) : ∀ n p, ConLecheX86.F2.Prove.Kept.Spare.spFind t k cj n p < 2 ^ 32
  | 0, _ => by unfold ConLecheX86.F2.Prove.Kept.Spare.spFind; lia
  | n + 1, p => by
    unfold ConLecheX86.F2.Prove.Kept.Spare.spFind
    split
    · lia
    · split
      · have := (t.w1 p).isLt; lia
      · exact spFind_lt t k cj n _

theorem ruleRead_lt (t : DImg) (c cj us : Nat) : ruleRead t c cj us < 2 ^ 32 := by
  unfold ruleRead
  split
  · have := (t.w1 (t.slotOf (ruleHash c cj us))).isLt; lia
  · exact spFind_lt _ _ _ _ _

theorem find_pre (x : FindArgs) (t : MachineData) :
    envFindC.pre x t = (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗
      EnvCells t.regs.r14.toBitVec x.e ∗ FuelCell t.regs.r14.toBitVec x.f) := rfl

theorem env_eq (S : BitVec 64) (e : EnvImg) (ovl : Bool) :
    EnvCells S e = ((cB e ovl ↦₆₄* cW e ovl) ∗ cRest S e ovl) :=
  SepProp.Entails.antisymm (env_to_split S e ovl) (env_of_split S e ovl)

theorem zext_toNat {r : BitVec 64} {n : Nat} (h : r.toNat = n) (hn : n < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 r)).toNat = n := by
  simp only [BitVec.toNat_setWidth]; lia

omit [XHost] in
theorem sw32_zero {r : BitVec 64} (hr : r.toNat < 2 ^ 32) (h : BitVec.setWidth 32 r = 0#32) : r.toNat = 0 := by
  have h2 := congrArg BitVec.toNat h
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h2
  lia

omit [XHost] in
theorem sw32_nz {r : BitVec 64} (hr : r.toNat < 2 ^ 32) (h : (BitVec.setWidth 32 r == 0#32) = false) :
    r.toNat ≠ 0 := by
  intro h0
  have : BitVec.setWidth 32 r = 0#32 := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; lia
  rw [this] at h; simp at h

omit [XHost] in
theorem off_eq {r b : BitVec 64} {j c : Nat} (hr : r.toNat = b.toNat + 8 * j) (hb : b.toNat + 8 * j + c < 2 ^ 64) :
    (r + BitVec.ofNat 64 c - b).toNat = 8 * j + c := by
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; lia

omit [XHost] in
theorem off_eq0 {r b : BitVec 64} {j : Nat} (hr : r.toNat = b.toNat + 8 * j) (hb : b.toNat + 8 * j < 2 ^ 64) :
    (r - b).toNat = 8 * j := by
  simp only [BitVec.toNat_sub]; lia

omit [XHost] in
theorem mcells_eq {V : Tables2} (x : RbaArgs V) (t : MachineData) (f : Nat) (ovl : Bool) :
    MCells x t f ovl = (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ V.cells t.regs.r14.toBitVec x.vi ∗
    (cB x.e ovl ↦₆₄* cW x.e ovl) ∗ cRest t.regs.r14.toBitVec x.e ovl ∗ FuelCell t.regs.r14.toBitVec f ∗
    LimitCell t.regs.r14.toBitVec x.lim ∗ WalkCells t.regs.r14.toBitVec x.gen x.wbase x.ws ∗
    DCells t.regs.r14.toBitVec 904#64 608#64 616#64 x.rt ∗ ConLecheX86.F2.Prove.Kept.XwCells t.regs.r14.toBitVec x.xw) := rfl

omit [XHost] in
/-- The rules' base: `rdx + 8 * (u32 at the high half)` as a number. -/
theorem rules_addr {d b w : BitVec 64} {L : Nat} (hd : d = b) (hb : b.toNat + 8 * L ≤ 2 ^ 64)
    (hw : fld w 32 32 + 2 ≤ L) :
    (d + BitVec.setWidth 64 (BitVec.setWidth 32 (w >>> 32)) * 8#64).toNat = b.toNat + 8 * (fld w 32 32 + 2 * 0) := by
  subst hd
  have h1 := ConLecheX86.Prove.Env.TblWord.sw_hi w
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, h1]
  lia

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
  lia

omit [XHost] in
theorem cmp32_eq {w r : BitVec 64} {a b : Nat} (hw : fld w 0 32 = a) (hr : r.toNat = b) (hb : b < 2 ^ 32)
    (h : BitVec.setWidth 32 w = BitVec.setWidth 32 r) : a = b := by
  have h2 := congrArg BitVec.toNat h
  simp only [BitVec.toNat_setWidth] at h2
  simp only [ConLecheX86.Prove.Store.fld, Nat.pow_zero, Nat.div_one] at hw
  lia

omit [XHost] in
theorem cmp32_ne {w r : BitVec 64} {a b : Nat} (hw : fld w 0 32 = a) (hr : r.toNat = b) (hb : b < 2 ^ 32)
    (h : (BitVec.setWidth 32 w == BitVec.setWidth 32 r) = false) : a ≠ b := by
  intro hab
  have h1 : BitVec.setWidth 32 w = BitVec.setWidth 32 r := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth]
    simp only [ConLecheX86.Prove.Store.fld, Nat.pow_zero, Nat.div_one] at hw
    lia
  rw [h1] at h; simp at h

omit [XHost] in
theorem ne1_32 {r : BitVec 64} {n : Nat} (hr : r.toNat = n) (hn : n < 2 ^ 32)
    (h : (BitVec.setWidth 32 r == 1#32) = false) : n ≠ 1 := by
  intro h1
  have : BitVec.setWidth 32 r = 1#32 := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; lia
  rw [this] at h; simp at h

omit [XHost] in
theorem dec32 {r : BitVec 64} {n : Nat} (hr : r.toNat = n) (h1 : 1 ≤ n) (hn : n < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 r - 1#32)).toNat = n - 1 := by
  simp only [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat]
  lia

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
  rw [BitVec.toNat_sub, hr]; simp only [BitVec.toNat_ofNat]; have := r.isLt; lia

/-- A return of `rule_body_at`: the contract's outcome. -/
theorem rba_ret {V : Tables2} {x : RbaArgs V} {R : SepProp} {ra : Int64} {t st : MachineData}
    (st' : Store) (img' : StoreImg2) (vi' : V.Img) (ws' : List (BitVec 64)) (gen' : BitVec 32) (f' : Nat)
    (rt' : DImg) (xw' : BitVec 32 × BitVec 32)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : RbaPost x t.regs.r14.toBitVec st.regs.rax.toBitVec.toNat st' img' vi' ws' gen' f' rt' xw')
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      (RbaMem x t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rsp.toBitVec img' vi' f' gen' ws' rt' xw' ∗ R)) :
    (rbaC V).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by lia)
  simp only [BitVec.sub_zero, memRegion_zero, emp_sepConj]
  refine Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_left ?_)) hm
  exact Entails.sepExists_right st' (Entails.sepExists_right img' (Entails.sepExists_right vi'
    (Entails.sepExists_right ws' (Entails.sepExists_right gen' (Entails.sepExists_right f'
      (Entails.sepExists_right rt' (Entails.sepExists_right xw' (SepProp.pure_intro hres))))))))

/-- `rba_ret` with the area as its lower part, the return slot and the three pushed words. -/
theorem rba_ret2 {V : Tables2} {x : RbaArgs V} {R : SepProp} {ra : Int64} {t st : MachineData}
    (st' : Store) (img' : StoreImg2) (vi' : V.Img) (ws' : List (BitVec 64)) (gen' : BitVec 32) (f' : Nat)
    (rt' : DImg) (xw' : BitVec 32 × BitVec 32) (a b c : BitVec 64) (hfit : x.lo.toNat + 32 ≤ t.regs.rsp.toBitVec.toNat)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : RbaPost x t.regs.r14.toBitVec st.regs.rax.toBitVec.toNat st' img' vi' ws' gen' f' rt' xw')
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ V.cells t.regs.r14.toBitVec vi' ∗
        EnvCells t.regs.r14.toBitVec x.e ∗ FuelCell t.regs.r14.toBitVec f' ∗ LimitCell t.regs.r14.toBitVec x.lim ∗
        WalkCells t.regs.r14.toBitVec gen' x.wbase ws' ∗ DCells t.regs.r14.toBitVec 904#64 608#64 616#64 rt' ∗
        ConLecheX86.F2.Prove.Kept.XwCells t.regs.r14.toBitVec xw' ∗ (StackCells x.lo (t.regs.rsp.toBitVec - 32#64) ∗ (memRegion (t.regs.rsp.toBitVec - 32#64) 8 ∗
          (((t.regs.rsp.toBitVec - 24#64) ↦₆₄ a) ∗ (((t.regs.rsp.toBitVec - 16#64) ↦₆₄ b) ∗
            ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ c)))))) ∗ R)) :
    (rbaC V).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine rba_ret st' img' vi' ws' gen' f' rt' xw' hrsp hdf hsaved hkept hres (Satisfies.mono ?_ hm)
  rw [rbaMem_eq]
  exact sepConj_mono_right (sepConj_mono_left (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
      (ConLecheX86.Prove.F5c.ILPTop.stack_close hfit a b c))))))))))

/-- A give-up: the `ends` outcome. -/
theorem rba_exh {V : Tables2} {x : RbaArgs V} {R : SepProp} {ra : Int64} {t st : MachineData} {a : Int64}
    (hg : GiveUp a) (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15) (hdf : st.df = false)
    (hkept : Kept t st) (hm : st.dmem ⊨ anyHeap ∗ R) :
    (rbaC V).Outcome 0 x R ra t ⟨st, a⟩ :=
  Or.inr ⟨⟨hg, h14, h15, hdf, hkept⟩, hm⟩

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
  · simp only [Handle] at hsp; lia
  · simp only [Handle] at hsp; lia
  · intro i hi
    rw [show usL.getD i 0 = usL[i] by simp [List.getD_eq_getElem?_getD, hi]]
    exact hhs i hi

omit [XHost] in
/-- The u32 number `m + 1` of a counted list at word `p` is the u32 cell `2 p + 1 + m`. -/
theorem u32Of_at (ws : List (BitVec 64)) (p m : Nat) : u32Of ws (2 * p + 1 + m) = u32At ws p (m + 1) := by
  unfold u32Of u32At Store.fld
  rw [show (2 * p + 1 + m) / 2 = p + (m + 1) / 2 by lia, show (2 * p + 1 + m) % 2 = (m + 1) % 2 by lia]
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
  refine ⟨hcnt, by lia, by lia, ?_, by lia⟩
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
  lia

end LP

end ConLecheX86.F2.Prove.Kept.RBA.Proof
