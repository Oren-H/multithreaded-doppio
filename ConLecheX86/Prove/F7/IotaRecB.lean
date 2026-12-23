import ConLecheX86.Prove.F7.IotaRecBase
import ConLecheX86.Prove.F7.KEnv
import ConLecheX86.Prove.Store.WordsAt
import ConLecheX86.Prove.Env.Base
import X86WP.Heap.Store
import X86WP.Loop.Tactic

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env
open ConLecheX86.Prove.F7.IotaB (IsName BufOK BufCells BufAcc hs)

namespace ConLecheX86.Prove.F7.IotaRecB

open ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.IotaRec

/-! ## The model of region B -/

section Model

variable (fe : EnvV) (eager : Bool) (k : KnotH) (d : Nat) (c us : Handle) (cv : CValH) (mI rP : Nat) (isK : Bool)
  (args : Array Handle) (cj usj : Handle) (cnP : Nat) (induct : Handle) (rl : RecRuleH) (margs : Array Handle)
  (usL : List Handle)

/-- The run after the comparand levels `cl`: case 3, then the rest of the certificate, then the reduct or `none`. -/
def afterL (cl : List Handle) : RM (Option Handle) :=
  (do
    if ← iotaCase3H fe eager k isK induct cl then okC fe eager k d cv mI rP args cj usj cnP rl margs usL cl
    else pure true : RM Bool) >>= fun ok => if ok then restD fe c us mI rP args cj margs cnP else pure none

def subRest (ps : List Handle) (i : Nat) (ds : List Handle) : RM (Option Handle) :=
  Red.substLsH cv.lps usL (ps.drop i) >>= fun cl =>
    afterL fe eager k d c us cv mI rP isK args cj usj cnP induct rl margs usL (ds ++ cl)

def lpRest (L : List Handle) (i : Nat) (ds : List Handle) : RM (Option Handle) :=
  paramLs (L.drop i) >>= fun ps => subRest fe eager k d c us cv mI rP isK args cj usj cnP induct rl margs usL
    (ds ++ ps) 0 []

end Model

section Runs

variable {α β : Type}

theorem findC_run {fe : EnvV} {σ : RState} {n : Handle} : Red.findC fe n σ = .ok (fe.findV σ.store n, σ) := rfl

end Runs

section ModelRuns

variable {fe : EnvV} {eager : Bool} {k : KnotH} {d : Nat} {c us : Handle} {cv : CValH} {mI rP : Nat} {isK : Bool}
  {args : Array Handle} {cj usj : Handle} {cvj : CValH} {cnP : Nat} {induct : Handle} {rl : RecRuleH}
  {margs : Array Handle} {usL : List Handle} {σ σ' : RState}

/-- `iotaNoCertH` elsewhere: the lookup of the constructor's type, its never-zero fact and its level count. -/
theorem noCert_notK {fe : EnvV} {induct : Handle} {n : Nat} {σ : RState} :
    iotaNoCertH fe false induct n σ =
      .ok ((match fe.findV σ.store induct with
        | some (.indInfo cvT caps) => caps.neverZero && cvT.lps.length == n
        | _ => false), σ) := by
  unfold iotaNoCertH ctorFamilyH
  simp only [Bool.false_eq_true, ite_false]
  rw [bind_assoc, RM.bind_ok ConLecheX86.Prove.F7.IotaRecB.findC_run]
  cases hf : fe.findV σ.store induct with
  | none => rfl
  | some ci => cases ci <;> rfl

/-- The comparand levels by the fire's kind (the model's `match rl.fire`). -/
def cmpM (lps usL : List Handle) (cvjL : List Handle) : RecRuleFireH → RM (List Handle)
  | .nested lvls _ => Red.substLsH lps usL lvls
  | .plain => do Red.substLsH lps usL (← paramLs cvjL)
  | .levels lvls => Red.substLsH lps usL lvls

end ModelRuns

section Facts

/-- Any assertion beside the frame weakens to `anyHeap`. -/
theorem end_any {m : DataMem} {P R X : SepProp} (hm : m ⊨ P) (he : P ⊢ R ∗ X) : m ⊨ anyHeap ∗ R :=
  SepProp.Satisfies.mono (SepProp.entails_trans he (by
    rw [sepConj_comm]; exact sepConj_mono_left (entails_anyHeap _))) hm

/-- A load the proof states itself, given to the stepper as an assumption. -/
theorem wpS_rd [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P : SepProp} {a : BitVec 64} {w : Width} {v : w.type} (hr : MemRd (Satisfies P) a w v)
    (k : MemRd (Satisfies P) a w v → wpS p Q E s (Satisfies P)) : wpS p Q E s (Satisfies P) := k hr

/-- A store the proof states itself, given to the stepper as an assumption. -/
theorem wpS_wr [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P : SepProp} {a : BitVec 64} {w : Width} {v : w.type} {M : DataMem → Prop} (hw : MemWr (Satisfies P) a w v M)
    (k : MemWr (Satisfies P) a w v M → wpS p Q E s (Satisfies P)) : wpS p Q E s (Satisfies P) := k hw

/-- A narrow read inside a word: the field `fld`. -/
theorem sw_fld (v : BitVec 64) (k n : Nat) : (v >>> k).setWidth n = BitVec.ofNat n (fld v k n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, fld, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_mod]

theorem fld_lt (v : BitVec 64) (k n : Nat) : fld v k n < 2 ^ n := Nat.mod_lt _ (Nat.two_pow_pos n)

theorem rd_fld {P F : SepProp} {a r : BitVec 64} {ws : List (BitVec 64)} {o j b c : Nat} {w : Width}
    (h : P ⊢ (a ↦₆₄* ws) ∗ F) (hr : r = a + BitVec.ofNat 64 (8 * o)) (hc : c = 8 * j + b)
    (hin : b + w.bytes ≤ 8) (hj : o + j < ws.length) :
    MemRd (Satisfies P) (r + BitVec.ofNat 64 c) w (BitVec.ofNat w.bits (fld (ws.getD (o + j) 0#64) (8 * b) w.bits)) := by
  have hm := MemRd.of_words64_word (j := o + j) (o := b) h hin hj
  rw [sw_fld] at hm
  have e : a + BitVec.ofNat 64 (8 * (o + j)) + BitVec.ofNat 64 b = r + BitVec.ofNat 64 c := by
    rw [hr, hc, Nat.mul_add, BitVec.ofNat_add, BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_assoc,
      BitVec.add_assoc]
  rwa [e] at hm

/-- **The u32 number `m` of a word list from word `p`** (`u32At`), at `a + 8 p + 4 m`. -/
theorem rd_u32 {P F : SepProp} {a : BitVec 64} {ws : List (BitVec 64)} {p m : Nat}
    (h : P ⊢ (a ↦₆₄* ws) ∗ F) (hj : p + m / 2 < ws.length) {ea : BitVec 64}
    (he : ea = a + BitVec.ofNat 64 (8 * p) + BitVec.ofNat 64 (4 * m)) :
    MemRd (Satisfies P) ea .W32 (BitVec.ofNat 32 (u32At ws p m)) := by
  have hm := rd_fld (o := p) (j := m / 2) (b := 4 * (m % 2)) (c := 4 * m) (w := .W32) h rfl (by omega)
    (by simp only [Width.bytes]; omega) hj
  rw [he]
  have e : 8 * (4 * (m % 2)) = 32 * (m % 2) := by omega
  rw [e] at hm
  exact hm

theorem zx_ofNat32 {v : Nat} (h : v < 2 ^ 32) : (BitVec.setWidth 64 (BitVec.ofNat 32 v)).toNat = v := by
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega

theorem any_here {X B : SepProp} : X ∗ B ⊢ X ∗ anyHeap := sepConj_mono_right (entails_anyHeap _)

theorem any_skip {A B X : SepProp} (h : B ⊢ X ∗ anyHeap) : A ∗ B ⊢ X ∗ anyHeap := by
  refine SepProp.entails_trans (sepConj_mono_right h) ?_
  rw [← sepConj_assoc, sepConj_comm A X, sepConj_assoc]
  exact any_here

theorem any_last {X : SepProp} : X ⊢ X ∗ anyHeap := by
  have h := sepConj_mono_right (P := X) (entails_anyHeap emp)
  rwa [sepConj_emp] at h

theorem any_chain {P Q A : SepProp} (h1 : P ⊢ Q ∗ anyHeap) (h2 : Q ⊢ A ∗ anyHeap) : P ⊢ A ∗ anyHeap := by
  refine SepProp.entails_trans h1 (SepProp.entails_trans (sepConj_mono_left h2) ?_)
  rw [sepConj_assoc]
  exact any_here

/-- **The recursor's area** (`RecArea`): one word list at `base`, as `crec_split`. -/
theorem area_split [XHost] {st : Store} {V : EnvV} {img : StoreImg} {e : EnvImg} {base : BitVec 64}
    {ws : List (BitVec 64)} {lim : Nat} (hc : RecArea e base ws lim) (hr : EnvRep st V img e) (ha : EnvAcc e) :
    lim ≤ ws.length ∧ WrOK base (8 * ws.length) ∧ base.toNat + 8 * ws.length ≤ 2 ^ 64 ∧
      ∀ S, EnvCells S e ⊢ (base ↦₆₄* ws) ∗ anyHeap := by
  obtain ⟨hb, hw, hl⟩ | ⟨hb, hw, hl⟩ := hc
  · subst hb hw hl
    refine ⟨hr.et_le, ha.1, hr.eb_geom.2, fun S => ?_⟩
    unfold EnvCells
    repeat (first | exact any_here | exact any_last | apply any_skip)
  · subst hb hw hl
    refine ⟨hr.rt_le, ha.2.2.2, (Nat.le_of_lt hr.rb_geom.2), fun S => ?_⟩
    unfold EnvCells
    repeat (first | exact any_here | exact any_last | apply any_skip)

/-- The environment's cells inside the knot's cells. -/
theorem kcells_env [XHost] (W : KView) {S B : BitVec 64} {x : KImg (KView.withEnv W)} {P F A : SepProp}
    (hP : P ⊢ KCells (KView.withEnv W) S B x ∗ F) (hE : EnvCells S x.env ⊢ A ∗ anyHeap) :
    P ⊢ A ∗ anyHeap := by
  have h0 : KCells (KView.withEnv W) S B x ⊢ EnvCells S x.env ∗ anyHeap := by
    show StoreCells B S x.img ∗ (KView.withEnv W).T.cells S x.tv ∗ EnvCells S x.env ∗ _ ∗ _ ⊢ _
    exact any_skip (any_skip any_here)
  exact any_chain (any_chain (SepProp.entails_trans hP any_here) h0) hE

/-- `andq $-16`: the multiple of 16 at or below. -/
theorem mask16 (a : BitVec 64) : (a &&& 18446744073709551600#64).toNat = 16 * (a.toNat / 16) := by
  rw [BitVec.toNat_and]
  have hM : (18446744073709551600#64).toNat = 18446744073709551600 := rfl
  rw [hM]
  have h1 : (a.toNat &&& 18446744073709551600) % 2 ^ 4 = 0 := by
    rw [Nat.and_mod_two_pow]; simp
  have h2 : (a.toNat &&& 18446744073709551600) / 2 ^ 4 = a.toNat / 16 := by
    rw [Nat.and_div_two_pow, show (18446744073709551600 : Nat) / 2 ^ 4 = 2 ^ 60 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
    have := a.isLt; omega
  omega

theorem decodeLList_mem {st : Store} :
    ∀ (us : List Handle) {L : List ConLeche.Level}, st.decodeLList us = some L → ∀ u ∈ us, (st.decodeL u).isSome
  | [], _, _, u, hu => absurd hu List.not_mem_nil
  | v :: vs, L, h, u, hu => by
    rw [Store.decodeLList] at h
    obtain ⟨a, b, ha, hb, -⟩ := ConLecheX86.Link.opt2_eq_some.1 h
    rcases List.mem_cons.1 hu with rfl | hu'
    · rw [ha]; rfl
    · exact decodeLList_mem vs hb u hu'

/-- The frame's 256 bytes (the frame, the pushes, the return cell) are writable. -/
theorem frame_wr [XHost] {lo r b : BitVec 64} (ha : StackArea lo r) (hb : b.toNat + 248 = r.toNat)
    (hl : lo.toNat ≤ b.toNat) : WrOK b 256 := by
  obtain ⟨_, h2, hw⟩ := ha
  refine hw.within ?_
  have := b.isLt; have := lo.isLt
  simp only [BitVec.toNat_sub]
  omega

theorem fb_toNat {t : MachineData} (h : 248 ≤ t.regs.rsp.toBitVec.toNat) :
    (fb t).toNat + 248 = t.regs.rsp.toBitVec.toNat := by
  unfold fb; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; have := t.regs.rsp.toBitVec.isLt; omega

theorem rdok_u32 [XHost] {a ea : BitVec 64} {N p m : Nat} (hw : WrOK a N)
    (he : ea = a + BitVec.ofNat 64 (8 * p) + BitVec.ofNat 64 (4 * m)) (hb : 8 * p + 4 * m + 4 ≤ N) (hN : N ≤ 2 ^ 64) :
    RdOK ea 4 := by
  refine RdOK.within_wr hw ?_
  have e : ea - a = BitVec.ofNat 64 (8 * p + 4 * m) := by
    rw [he, BitVec.ofNat_add]; bv_omega
  rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

theorem hs_take_set {cs : List (BitVec 32)} {i : Nat} {v : BitVec 32} (hi : i < cs.length) :
    hs ((cs.set i v).take (i + 1)) = hs (cs.take i) ++ [v.toNat] := by
  rw [List.take_add_one, List.take_set_of_le (Nat.le_refl i), List.getElem?_set]
  simp [hs, hi]

theorem decodeL_isSome_ext {st st' : Store} (hx : st.Ext st') {h : Handle} (hd : (st.decodeL h).isSome) :
    (st'.decodeL h).isSome := by
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hd
  rw [ConLecheX86.Link.decodeL_ext hx hu]; rfl

theorem viewL_isSome_ext {st st' : Store} (hx : st.Ext st') {h : Handle} (hd : (st.viewL? h).isSome) :
    (st'.viewL? h).isSome := by
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hd
  rw [hx.viewL? hu]; rfl

end Facts

/-! ## Part 3: the cut table of region B -/

section Cuts

/-- The comparand level count `n` (`r12`). -/
abbrev NL {V : KView} (g : IRG V) : Nat := recFireLevelCountH g.rl g.cvj.lps

/-- The levels of a fire record (none for `.plain`). -/
def fireLvls : RecRuleFireH → List Handle
  | .nested lvls _ => lvls
  | .levels lvls => lvls
  | .plain => []

theorem fire_at {ws : List (BitVec 64)} {lim f : Nat} {fi : RecRuleFireH} (h : FireAt ws lim f fi)
    (hp : fi ≠ .plain) :
    0 < f ∧ f + 1 + ((fireLvls fi).length + 1) / 2 ≤ lim ∧
      ∀ i (hi : i < (fireLvls fi).length), u32At ws (f + 1) i = (fireLvls fi)[i] := by
  cases fi with
  | plain => exact absurd rfl hp
  | levels lvls => exact ⟨h.1, h.2.1, h.2.2.2.2⟩
  | nested lvls pins => exact ⟨h.1, h.2.1, h.2.2.2.2.1⟩

theorem nl_fire {rl : RecRuleH} {L : List Handle} (hp : rl.fire ≠ .plain) :
    recFireLevelCountH rl L = (fireLvls rl.fire).length := by
  unfold recFireLevelCountH
  cases h : rl.fire with
  | plain => exact absurd h hp
  | levels lvls => rfl
  | nested lvls pins => rfl

theorem nl_plain {rl : RecRuleH} {L : List Handle} (hp : rl.fire = .plain) : recFireLevelCountH rl L = L.length := by
  unfold recFireLevelCountH; rw [hp]

theorem fireLive_lvls {st : Store} {fi : RecRuleFireH} (h : FireLive st fi) :
    ∀ l ∈ fireLvls fi, (st.decodeL l).isSome := by
  cases fi with
  | plain => intro l hl; simp [fireLvls] at hl
  | levels lvls => exact h
  | nested lvls pins => exact h.1

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH) (n : Nat)
  (x : KArgs (KView.withEnv W) IRA) (R : SepProp) (ra : Int64) (t : MachineData)

/-- What `EntryT` gives: the stack area, the slack, the limit, the image's access facts, the call's registers. -/
theorem entryT_facts (h : EntryT W K n x t) :
    StackArea x.lo t.regs.rsp.toBitVec ∧ x.lo.toNat + cStackSlack ≤ x.lim.toNat ∧
      x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧ IRA.regs x.σ x.a t ∧ KAcc (KView.withEnv W) x.S x.B x.x ∧
      t.regs.r14.toBitVec = x.S ∧ t.regs.r15.toBitVec = x.B := by
  obtain ⟨_, _, ⟨⟨h14, h15, hregs, _, _, _, hlo, _⟩, _⟩, ⟨hacc, _, harea⟩, hlim⟩ := h
  exact ⟨harea, hlo, hlim, hregs, hacc, h14, h15⟩

/-- `afterL` at the arguments and the ghosts (`isK = false`: region B's case 3). -/
def AL (g : IRG (KView.withEnv W)) (cl : List Handle) : RM (Option Handle) :=
  afterL x.fe x.e (K x.fe n x.e) x.a.d x.a.c x.a.us x.a.cv x.a.mI x.a.rP false (argsA x.a) g.cj g.usj g.cnP
    g.induct g.rl g.margs.toArray g.usL cl

/-- `subRest` at the arguments and the ghosts. -/
def SR (g : IRG (KView.withEnv W)) (ps : List Handle) (i : Nat) (ds : List Handle) : RM (Option Handle) :=
  subRest x.fe x.e (K x.fe n x.e) x.a.d x.a.c x.a.us x.a.cv x.a.mI x.a.rP false (argsA x.a) g.cj g.usj g.cnP
    g.induct g.rl g.margs.toArray g.usL ps i ds

/-- `lpRest` at the arguments and the ghosts (the constructor's level names). -/
def LR (g : IRG (KView.withEnv W)) (i : Nat) (ds : List Handle) : RM (Option Handle) :=
  lpRest x.fe x.e (K x.fe n x.e) x.a.d x.a.c x.a.us x.a.cv x.a.mI x.a.rP false (argsA x.a) g.cj g.usj g.cnP
    g.induct g.rl g.margs.toArray g.usL g.cvj.lps i ds

/-- What holds at every cut of region B after the K test: the base's facts, `r12 = n`, R1/R3, `isK = false`,
`usL` = `lsView us`. -/
def BC (g : IRG (KView.withEnv W)) (s : MachineData) : Prop :=
  InPre W K n x t g s ∧ FrB x.a x.x.env g ∧ MB x.a x.x.env t g ∧ MB2 g ∧ x.lim.toNat ≤ g.sp.toNat ∧
    s.regs.r12.toBitVec.toNat = NL g ∧ MN g ∧ x.a.isK = false ∧
    g.σc.store.viewLs? x.a.us = some g.usL ∧ g.usL.length = x.a.cv.lps.length

def BF (g : IRG (KView.withEnv W)) : Prop :=
  g.sp = g.lb ∧ slot g.fr 18 = g.lb ∧ (slot g.fr 19).toNat = NL g ∧ g.lvs.length = NL g ∧
    g.lb.toNat + rnd16 (NL g) = g.mb.toNat

inductive BCut (V : KView) where
  | nocert (g : IRG V)
  | case3 (g : IRG V)
  | lp (g : IRG V) (i : Nat)
  | cp (g : IRG V) (i : Nat)
  | sub (g : IRG V) (ps : List Handle) (i : Nat)

def cutsB : Cuts (BCut (KView.withEnv W)) where
  lab
    | .nocert _ => "iota_rec__nocert"
    | .case3 _ => "iota_rec__case3"
    | .lp .. => "iota_rec__lp"
    | .cp .. => "iota_rec__cp"
    | .sub .. => "iota_rec__sub"
  pre
    | .nocert g => fun s => InPre W K n x t g s ∧ FrB x.a x.x.env g ∧ MB x.a x.x.env t g ∧ MB2 g ∧ MN g ∧
        g.sp = g.mb ∧ x.lim.toNat ≤ g.sp.toNat ∧ s.regs.r12.toBitVec.toNat = NL g ∧
        theRun W K n x x.σ = RB W K n x g g.σc
    | .case3 g => fun s => BC W K n x t g s ∧ g.sp = g.mb ∧
        theRun W K n x x.σ = (cmpM x.a.cv.lps g.usL g.cvj.lps g.rl.fire >>= AL W K n x g) g.σc
    | .lp g i => fun s => BC W K n x t g s ∧ BF W g ∧ g.rl.fire = .plain ∧ i ≤ NL g ∧
        s.regs.rbx.toBitVec.toNat = i ∧ (∀ v ∈ hs (g.lvs.take i), (g.σc.store.viewL? v).isSome) ∧
        theRun W K n x x.σ = LR W K n x g i (hs (g.lvs.take i)) g.σc
    | .cp g i => fun s => BC W K n x t g s ∧ BF W g ∧ g.rl.fire ≠ .plain ∧ s.regs.rax.toBitVec = slot g.fr 17 ∧
        i ≤ NL g ∧ s.regs.rbx.toBitVec.toNat = i ∧ hs (g.lvs.take i) = (fireLvls g.rl.fire).take i ∧
        theRun W K n x x.σ = SR W K n x g (fireLvls g.rl.fire) 0 [] g.σc
    | .sub g ps i => fun s => BC W K n x t g s ∧ BF W g ∧ i ≤ NL g ∧ s.regs.rbx.toBitVec.toNat = i ∧
        ps.length = NL g ∧ hs (g.lvs.drop i) = ps.drop i ∧ (∀ p ∈ ps, (g.σc.store.decodeL p).isSome) ∧
        (∀ v ∈ hs (g.lvs.take i), (g.σc.store.viewL? v).isSome) ∧
        theRun W K n x x.σ = SR W K n x g ps i (hs (g.lvs.take i)) g.σc
  mem
    | .nocert g => fun _ => SepProp.Satisfies (InMem W x R ra t g (Buf g.mb g.mvs))
    | .case3 g => fun _ => SepProp.Satisfies (InMem W x R ra t g (Buf g.mb g.mvs))
    | .lp g _ => fun _ => SepProp.Satisfies (InMem W x R ra t g (Buf g.lb g.lvs ∗ Buf g.mb g.mvs))
    | .cp g _ => fun _ => SepProp.Satisfies (InMem W x R ra t g (Buf g.lb g.lvs ∗ Buf g.mb g.mvs))
    | .sub g _ _ => fun _ => SepProp.Satisfies (InMem W x R ra t g (Buf g.lb g.lvs ∗ Buf g.mb g.mvs))
  meas
    | .nocert _ => fun _ => 2 ^ 70
    | .case3 _ => fun _ => 2 ^ 69
    | .lp _ i => fun _ => 2 ^ 66 + (2 ^ 64 - i)
    | .cp _ i => fun _ => 2 ^ 66 + (2 ^ 64 - i)
    | .sub _ _ i => fun _ => 2 ^ 64 - i

set_option x86wp.loop.litIndex true in
set_option maxHeartbeats 4000000 in
theorem r_cp {k : Nat} (hk : XInfixAt code k) (g : IRG (KView.withEnv W)) (i : Nat) :
    (cutsB W K n x R ra t).Region (Post W K n x R ra t) (.cp g i) := by
  xenter hk
  obtain ⟨⟨hIn, hFrB, hMB, hMB2, hlim, h12, hgap, hK, hus, husl⟩, ⟨hspl, h18, h19, hlvs, hlbm⟩, hpl, hax, hi,
    hbx, htk, hrun⟩ := hpre
  have hIn0 := hIn
  obtain ⟨hT, hbp, hsp, h14, h15, hdf, hkept, hal, hlo, hsf, hrep, hgeo, hext, hφ, hfr, hfe, hra⟩ := hIn
  obtain ⟨harea, hslack, hlimt, hregs, haccx, h14t, h15t⟩ := entryT_facts W K n x t hT
  have hfbn := fb_toNat (t := t) (by unfold cStackSlack at hslack; omega)
  have hFw : WrOK s.regs.rbp.toBitVec 256 := by rw [hbp]; exact frame_wr harea hfbn (by omega)
  have hnl : NL g = (fireLvls g.rl.fire).length := nl_fire hpl
  simp only [InMem, Frame, Buf, BufCells]
  rw [← hbp]
  xrun hk
  case ht.h =>
    rename_i heq _
    have hiN : i = NL g := by
      have := congrArg BitVec.toNat heq; omega
    have htk' : hs g.lvs = fireLvls g.rl.fire := by
      rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)] at htk; exact htk
    have hfl : ∀ rl ∈ x.a.rules, FireLive x.σ.store rl.fire := hregs.2.2.2.2.2.2.2.2.2.2.2.2.2
    have hrl : g.rl ∈ x.a.rules := List.mem_of_find?_eq_some hMB.2.2.1
    xcut (.sub g (fireLvls g.rl.fire) 0)
    · refine ⟨⟨hIn0, hFrB, hMB, hMB2, hlim, h12, hgap, hK, hus, husl⟩, ⟨hspl, h18, h19, hlvs, hlbm⟩,
        by first | trivial | omega, by first | trivial | rfl, hnl.symm, by first | exact htk' | simp [htk'], ?_, ?_, hrun⟩
      · exact fun p hp => decodeL_isSome_ext hext (fireLive_lvls (hfl g.rl hrl) p hp)
      · intro v hv; simp [hs] at hv
    · simp only [InMem, Frame, Buf, BufCells]
      rw [← hbp]
      xsep hm
    · omega
  case h.hf =>
    rename_i hne
    have hiN : i < NL g := by
      have : i ≠ NL g := by
        intro he; apply absurd hne; simp only [beq_iff_eq, Bool.not_eq_false]
        apply BitVec.eq_of_toNat_eq; omega
      omega
    have hru : RuleAt g.aws g.alim g.rw g.rl := hMB.2.1
    obtain ⟨-, -, -, -, hfa⟩ := hru
    obtain ⟨hf0, hflim, hfv⟩ := fire_at hfa hpl
    have hs17 : slot g.fr 17 = x.a.base + BitVec.ofNat 64 (8 * fld (g.aws.getD (g.rw + 1) 0) 32 32) := by
      rw [hFrB.2.2.2.2.2.2.2.2.2, fireAddr, if_neg (by omega)]
    obtain ⟨hRA, -, -⟩ := hra
    have henv : g.xc.env = x.x.env := hgeo.2.2.1
    rw [← henv] at hRA
    obtain ⟨hlimA, hwA, hgA, hEA⟩ := area_split hRA hrep.2.2.1.1 (henv ▸ haccx.2.2.1)
    have he : s.regs.rax.toBitVec + s.regs.rbx.toBitVec * 4#64 + 8#64 =
        x.a.base + BitVec.ofNat 64 (8 * (fld (g.aws.getD (g.rw + 1) 0) 32 32 + 1)) + BitVec.ofNat 64 (4 * i) := by
      rw [hax, hs17]; bv_omega
    have hrd : RdOK (s.regs.rax.toBitVec + s.regs.rbx.toBitVec * 4#64 + 8#64) 4 :=
      rdok_u32 hwA he (by omega) (by omega)
    refine wpS_rd (rd_u32 (kcells_env W (S := x.S) (B := x.B) (x := g.xc) (by xent) (hEA _)) (by omega) he)
      (fun hr => ?_)
    have h18' : g.fr.getD 18 0#64 = g.lb := h18
    have hmbf := hMB.2.2.2.2.2.2.2.2.2.2.2
    have hr4 : (s.regs.rbx.toBitVec * 4#64).toNat = 4 * i := by
      rw [BitVec.toNat_mul, hbx]; simp only [BitVec.toNat_ofNat]; omega
    have hk4 : (g.fr.getD 18 0#64 + s.regs.rbx.toBitVec * 4#64 - g.lb).toNat = 4 * i := by
      rw [h18', X86WP.bv_add_sub_cancel_left, hr4]
    have hr16 : 4 * NL g ≤ rnd16 (NL g) := by unfold rnd16; omega
    have hlo' : x.lo.toNat ≤ g.lb.toNat := hspl ▸ hlo
    have hsf' : g.lb.toNat ≤ (fb t).toNat := hspl ▸ hsf
    have hea : (g.fr.getD 18 0#64 + s.regs.rbx.toBitVec * 4#64).toNat = g.lb.toNat + 4 * i := by
      rw [h18', BitVec.toNat_add, hr4]; have := g.mb.isLt; omega
    have hwb : WrOK (g.fr.getD 18 0#64 + s.regs.rbx.toBitVec * 4#64) 4 := by
      refine harea.2.2.within ?_
      have := x.lo.isLt
      rw [BitVec.toNat_sub, hea]
      omega
    have hu32 := fld_lt (g.aws.getD (fld (g.aws.getD (g.rw + 1) 0#64) 32 32 + 1 + i / 2) 0#64) (32 * (i % 2)) 32
    refine wpS_wr (MemWr.of_words32_in (a := g.lb) (vs := g.lvs)
      (v := BitVec.ofNat 32 (u32At g.aws (fld (g.aws.getD (g.rw + 1) 0#64) 32 32 + 1) i)) (by xent) hk4 (by omega)
      (by omega)) (fun hw => ?_)
    xrun hk
    have hmb := g.mb.isLt
    have hlt : u32At g.aws (fld (g.aws.getD (g.rw + 1) 0#64) 32 32 + 1) i < 2 ^ 32 := by
      unfold u32At; exact hu32
    have hvn : (BitVec.ofNat 32 (u32At g.aws (fld (g.aws.getD (g.rw + 1) 0#64) 32 32 + 1) i)).toNat =
        (fireLvls g.rl.fire)[i]'(by omega) := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; exact hfv i (by omega)
    have hi4 : 4 * i / 4 = i := by omega
    rw [hi4]
    have hil : i < g.lvs.length := by omega
    have htk2 : hs ((g.lvs.set i (BitVec.ofNat 32 (u32At g.aws (fld (g.aws.getD (g.rw + 1) 0#64) 32 32 + 1) i))).take
        (i + 1)) = (fireLvls g.rl.fire).take (i + 1) := by
      rw [hs_take_set hil, htk, hvn, List.take_add_one, List.getElem?_eq_getElem (by omega)]; rfl
    have hbx' : (s.regs.rbx.toBitVec + 1#64).toNat = i + 1 := by
      rw [BitVec.toNat_add, hbx]; simp only [BitVec.toNat_ofNat]; omega
    xcut (.cp { g with lvs := (g.lvs.set i
      (BitVec.ofNat 32 (u32At g.aws (fld (g.aws.getD (g.rw + 1) 0#64) 32 32 + 1) i))) } (i + 1))
    · refine ⟨⟨hIn0, hFrB, hMB, hMB2, hlim, h12, hgap, hK, hus, husl⟩,
        ⟨hspl, h18, h19, by simp only [List.length_set]; exact hlvs, hlbm⟩, hpl, hax,
        by (try simp only [hbx']); exact (by omega : i + 1 ≤ NL g), hbx', htk2, hrun⟩
    · simp only [InMem, Frame, Buf, BufCells, List.length_set]
      rw [← hbp]
      xsep hm
    · omega

/-- A wrapper the stepper's searches do not look into (they run `omega` and `assumption` over the context). -/
structure lp_Hide (p : Prop) : Prop where
  out : p

omit [XHost] in
/-- A level handle the store views lies below `2^32` (`movl` keeps it). -/
theorem lp_viewL_lt32 {st : Store} (hwf : st.WF) {h : Handle} (hv : (st.viewL? h).isSome) : h < 2 ^ 32 := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hv
  exact (handle_bounds hwf (ConLecheX86.Link.node?_of_viewL hv)).2

omit [XHost] in
/-- The head of a dropped list of cells: cell `i`'s handle. -/
theorem sb_drop_get {cs : List (BitVec 32)} {ps : List Handle} {i : Nat} (h : hs (cs.drop i) = ps.drop i)
    (hc : i < cs.length) (hp : i < ps.length) : (cs.getD i 0#32).toNat = ps[i] := by
  have e := congrArg (fun l : List Nat => l[0]?) h
  simp only [hs, List.getElem?_map, List.getElem?_drop, Nat.add_zero, List.getElem?_eq_getElem hc,
    List.getElem?_eq_getElem hp, Option.map_some, Option.some.injEq] at e
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc, Option.getD_some]
  exact e

omit [XHost] in
/-- One more cell dropped. -/
theorem sb_drop_succ {cs : List (BitVec 32)} {ps : List Handle} {i : Nat} (h : hs (cs.drop i) = ps.drop i) :
    hs (cs.drop (i + 1)) = ps.drop (i + 1) := by
  have e := congrArg (List.drop 1) h
  simp only [hs, ← List.map_drop, List.drop_drop] at e ⊢
  exact e

omit [XHost] in
/-- A level node's handle lies below `2^32`. -/
theorem sb_viewL_lt32 {st : Store} (hwf : st.WF) {h : Handle} (hv : (st.viewL? h).isSome) : h < 2 ^ 32 := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hv
  exact (handle_bounds hwf (ConLecheX86.Link.node?_of_viewL hv)).2

omit [XHost] in
theorem sb_pts32_region (a : BitVec 64) (v : BitVec 32) : (a ↦₃₂ v) ⊢ memRegion a 4 := by
  have h := hpick_region_of_pts32 (Q := (a ↦₃₂ v) ∗ emp) (F := emp) (SepProp.entails_refl _)
  rw [sepConj_emp, sepConj_emp] at h
  exact h

omit [XHost] in
theorem sb_words32_region (a : BitVec 64) (cs : List (BitVec 32)) (h : 4 * cs.length ≤ 2 ^ 64) :
    ConLecheX86.Prove.Store.pointsToWords32 a cs ⊢ memRegion a (4 * cs.length) := by
  induction cs generalizing a with
  | nil =>
    rw [ConLecheX86.Prove.Store.pointsToWords32_nil, List.length_nil, Nat.mul_zero, memRegion_zero]
    exact SepProp.entails_refl _
  | cons w cs ih =>
    rw [ConLecheX86.Prove.Store.pointsToWords32_cons, List.length_cons,
      show 4 * (cs.length + 1) = 4 + 4 * cs.length by omega,
      memRegion_split a 4 (4 * cs.length) (by simp only [List.length_cons] at h; omega)]
    exact sepConj_mono (sb_pts32_region a w) (ih (a + 4#64) (by simp only [List.length_cons] at h; omega))

omit [XHost] in
theorem sb_b_false {r : BitVec 64} {b : Bool} (hb : r.toNat = b.toNat) (h : BitVec.setWidth 32 r = 0#32) :
    b = false := by
  have e := congrArg BitVec.toNat h
  rw [BitVec.toNat_setWidth, hb] at e
  cases b <;> simp_all

omit [XHost] in
theorem sb_b_true {r : BitVec 64} {b : Bool} (hb : r.toNat = b.toNat)
    (h : (BitVec.setWidth 32 r == 0#32) = false) : b = true := by
  cases b
  · exfalso; apply absurd h; simp only [beq_iff_eq, Bool.not_eq_false]
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, hb]; rfl
  · rfl

omit [XHost] in
theorem sb_mono_frame {P Q A A' T : SepProp} (h1 : P ⊢ A ∗ Q) (h2 : A ⊢ A') (h3 : A' ∗ Q ⊢ T) : P ⊢ T :=
  SepProp.entails_trans h1 (SepProp.entails_trans (sepConj_mono_left h2) h3)

theorem c3_bytesW_W32_surj (bs : List (BitVec 8)) (hl : bs.length = 4) :
    ∃ v : BitVec 32, bytesW .W32 v = bs := by
  refine ⟨BitVec.ofInt 32 (Int.ofBytes (bs.map UInt8.ofBitVec)), ?_⟩
  have hb := Int.toBytes_bmod_ofBytes 4 (bs.map UInt8.ofBitVec) (by simp [hl])
  simp only [bytesW, Width.bytes, Width.bits, BitVec.toInt_ofInt]
  rw [show (2 : Nat) ^ 32 = 256 ^ 4 by decide, hb]
  simp [List.map_map, Function.comp_def]

/-- **The memory's existential opened in front of a run** (at the fourth conjunct). -/
theorem c3_wpS_split {α : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B C X F : SepProp} {Pc : α → SepProp} (hX : X ⊢ ∃∗ c, Pc c)
    (h : ∀ c, wpS p Q E s (Satisfies (A ∗ B ∗ C ∗ Pc c ∗ F))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ C ∗ X ∗ F)) := by
  intro m hm
  have hm' := Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_left hX)))) hm
  simp only [sepExists_sepConj_left, sepExists_sepConj_right] at hm'
  obtain ⟨hh, ⟨c, hc⟩, hk⟩ := hm'
  exact h c m ⟨hh, hc, hk⟩

/-- The answer of `iotaNoCertH` (not K) at a found record `c`. -/
def nc_val (c : CInfoH) (m : Nat) : Bool :=
  match c with
  | .indInfo cvT caps => caps.neverZero && cvT.lps.length == m
  | _ => false

omit [XHost] in
/-- The kind byte is not 4: not an IND. -/
theorem nc_kind_ne {ws : List (BitVec 64)} {lim o : Nat} {c : CInfoH} (hok : CRecOK ws lim o c)
    (h : (BitVec.ofNat 8 (fld (ws.getD o 0#64) 0 8) == 4#8) = false) (m : Nat) : nc_val c m = false := by
  cases c with
  | indInfo cvT caps =>
    have hk : fld (ws.getD o 0#64) 0 8 = 4 := hok.2.2.2.2.1
    rw [hk] at h; exact absurd h (by decide)
  | _ => rfl

omit [XHost] in
/-- The kind byte is 4: an IND. -/
theorem nc_kind_eq {ws : List (BitVec 64)} {lim o : Nat} {c : CInfoH} (hok : CRecOK ws lim o c)
    (h : BitVec.ofNat 8 (fld (ws.getD o 0#64) 0 8) = 4#8) : ∃ cv caps, c = .indInfo cv caps := by
  have hK := hok.2.2.2.2
  cases c with
  | indInfo cvT caps => exact ⟨cvT, caps, rfl⟩
  | axiomInfo _ => have hk : fld (ws.getD o 0#64) 0 8 = 1 := hK; rw [hk] at h; exact absurd h (by decide)
  | defnInfo _ _ _ => have hk : fld (ws.getD o 0#64) 0 8 = 2 := hK.1; rw [hk] at h; exact absurd h (by decide)
  | thmInfo _ => have hk : fld (ws.getD o 0#64) 0 8 = 3 := hK; rw [hk] at h; exact absurd h (by decide)
  | ctorInfo _ _ _ _ => have hk : fld (ws.getD o 0#64) 0 8 = 5 := hK.1; rw [hk] at h; exact absurd h (by decide)
  | recInfo _ _ _ _ _ => have hk : fld (ws.getD o 0#64) 0 8 = 6 := hK.1; rw [hk] at h; exact absurd h (by decide)

omit [XHost] in
/-- The never-zero bit set. -/
theorem nc_zx (p : Nat) (h : p < 2 ^ 32) : BitVec.setWidth 64 (BitVec.ofNat 32 p) = BitVec.ofNat 64 p := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

end Cuts

end ConLecheX86.Prove.F7.IotaRecB
