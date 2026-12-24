import ConLecheX86.F2.Prove.F7.ByteLit.ReduceByte.Core
import ConLecheX86.F2.Prove.F7.ReduceNatBase
import ConLecheX86.Prove.F7.ReduceNatSucc

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.F7.ReduceByte
noncomputable section
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7
open ConLecheX86.F2.Prove.F7.ReduceNat (CPre re)
open ConLecheX86.Prove.F7.ReduceNat (FrameC t_of_s sub24_nat sub24_8 sub24_al off24_8 off24_16)
open ConLecheX86.Prove.F7.RecEtaTele (any_drop)

/-- `testl $2048` on a header unit tests the bit of a large numeral. -/
theorem bit11 (w : BitVec 32) : (w &&& 2048#32 = 0#32) ↔ ConLecheX86.Prove.Store.fld (w.setWidth 64) 11 1 = 0 := by
  have hb : w.toNat.testBit 11 = decide (w.toNat / 2 ^ 11 % 2 = 1) := Nat.testBit_eq_decide_div_mod_eq
  have key : (w &&& 2048#32).toNat = w.toNat &&& 2 ^ 11 := by rw [BitVec.toNat_and]; rfl
  unfold ConLecheX86.Prove.Store.fld
  rw [zext32]
  constructor
  · intro h
    have h2 := congrArg BitVec.toNat h
    rw [key] at h2
    have h3 := congrArg (fun z => z.testBit 11) h2
    simp only [Nat.testBit_and, Nat.testBit_two_pow_self, Bool.and_true, BitVec.toNat_ofNat] at h3
    rw [hb] at h3
    simp at h3
    lia
  · intro h
    apply BitVec.eq_of_toNat_eq
    rw [key]
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and, Nat.testBit_two_pow, BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_testBit]
    by_cases hi : 11 = i
    · subst hi; rw [hb]; simp; lia
    · simp [hi]

theorem nat_small {st : Store} {us : List (BitVec 32)} (hp : PayloadOK2 st us) {h n : Nat}
    (hv : st.viewE? h = some (.natLit n)) (hz : us.getD h 0#32 &&& 2048#32 = 0#32) :
    n < 2 ^ 64 ∧ u64At us (h + 2) = BitVec.ofNat 64 n := by
  have hn := ConLecheX86.Link.node?_of_viewE hv
  have hb : (ConLecheX86.Prove.Store.fld (hdrAt us h) 11 1 = 1) = (2 ^ 64 ≤ n) := hp.natBit2 h _ hn
  have h0 : ConLecheX86.Prove.Store.fld (hdrAt us h) 11 1 = 0 := (bit11 _).1 hz
  have hs : n < 2 ^ 64 := by
    refine Nat.lt_of_not_le fun h1 => ?_
    rw [← hb, h0] at h1; exact absurd h1 (by decide)
  exact ⟨hs, (hp.fixW2 h _ hn (by simp only [genFixed, decide_eq_true_eq]; exact hs)).1⟩

theorem nat_big {st : Store} {us : List (BitVec 32)} (hp : PayloadOK2 st us) {h n : Nat}
    (hv : st.viewE? h = some (.natLit n)) (hz : (us.getD h 0#32 &&& 2048#32 == 0#32) = false) : 2 ^ 64 ≤ n := by
  have hn := ConLecheX86.Link.node?_of_viewE hv
  have hb : (ConLecheX86.Prove.Store.fld (hdrAt us h) 11 1 = 1) = (2 ^ 64 ≤ n) := hp.natBit2 h _ hn
  have h0 : ¬ ConLecheX86.Prove.Store.fld (hdrAt us h) 11 1 = 0 := by
    intro h1
    have h2 : us.getD h 0#32 &&& 2048#32 = 0#32 := (bit11 _).2 h1
    rw [h2] at hz; exact absurd hz (by decide)
  rw [← hb]
  unfold ConLecheX86.Prove.Store.fld at h0 ⊢; lia

/-- The register `r` holds the index `n`: its value, or `2^64 - 1` where it does not fit. -/
def Idx (r : BitVec 64) (n : Nat) : Prop := (r.toNat = n) ∨ (r.toNat = 2 ^ 64 - 1 ∧ 2 ^ 64 ≤ n)

/-- Below a length of at most `2^32` the register is the index. -/
theorem Idx.lt_iff {r : BitVec 64} {n len : Nat} (h : Idx r n) (hl : len < 2 ^ 32) : r.toNat < len ↔ n < len := by
  rcases h with h | ⟨h1, h2⟩ <;> lia

theorem Idx.eq_of_lt {r : BitVec 64} {n len : Nat} (h : Idx r n) (hl : len < 2 ^ 32) (hlt : r.toNat < len) :
    r.toNat = n := by
  rcases h with h | ⟨h1, h2⟩ <;> lia

/-- A flag in `eax` that `testl` finds zero. -/
theorem ok_false {r : BitVec 64} {ok : Bool} (h : r.toNat = ok.toNat) (hz : BitVec.setWidth 32 r = 0#32) :
    ok = false := by
  cases ok with
  | false => rfl
  | true =>
    exfalso
    have h2 := congrArg BitVec.toNat hz
    rw [BitVec.toNat_setWidth, h] at h2; exact absurd h2 (by decide)

/-- A flag in `eax` that `testl` finds not zero. -/
theorem ok_true {r : BitVec 64} {ok : Bool} (h : r.toNat = ok.toNat) (hz : (BitVec.setWidth 32 r == 0#32) = false) :
    ok = true := by
  cases ok with
  | true => rfl
  | false =>
    exfalso
    have e : BitVec.setWidth 32 r = 0#32 := by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, h]; rfl
    rw [e] at hz; exact absurd hz (by decide)

section Region

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)

/-- The model's run of the whole function. -/
abbrev rbM (f : Nat) (x : KArgs V HD) : RM (Option Handle) := reduceByteHF2 (K x.fe f x.e) x.fe x.a.d x.a.i

inductive Cut
  | entry
  /-- the head is the constant `c`, applied to `b` -/
  | one (f1 b c us : Handle)
  /-- the bytes `tb` and the index `n` -/
  | get (σc : RState) (xc : KImg V) (φc : Nat) (tb : Handle) (n : Nat)
  /-- the model's answer is `none` -/
  | none (σc : RState) (xc : KImg V) (φc : Nat)

/-- The memory inside the frame, at the image `xc` and the fuel `φc`. -/
def CMem (x : KArgs V HD) (R : SepProp) (ra : Int64) (t : MachineData) (xc : KImg V) (φc : Nat) : SepProp :=
  FrameC ra t ∗ ((KCells V x.S x.B xc ∗ KnotWords x.S x.lim φc x.e ∗
    memRegion x.lo ((t.regs.rsp.toBitVec - 24#64).toNat - x.lo.toNat)) ∗ R)

def cuts (f : Nat) (x : KArgs V HD) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (Cut V) where
  lab
    | .entry => "reduce_byte" | .one .. => "reduce_byte__one" | .get .. => "reduce_byte__get"
    | .none .. => "reduce_byte__none"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (reduceByteC V K f).args x s ∧ (reduceByteC V K f).acc x s
    | .one f1 b c us => fun s => CPre V f x t x.σ x.x x.φ s ∧ s.regs.rax.toBitVec.toNat = f1 ∧
        s.regs.rbp.toBitVec.toNat = b ∧ x.σ.store.viewE? x.a.i = some (.app f1 b) ∧
        x.σ.store.viewE? f1 = some (.const c us) ∧ x.σ.store.viewLs? us = some []
    | .get σc xc φc tb n => fun s => CPre V f x t σc xc φc s ∧ s.regs.rbx.toBitVec.toNat = tb ∧
        Idx s.regs.rbp.toBitVec n ∧ (σc.store.viewB? tb).isSome ∧ rbM V K f x x.σ = getRest x.fe tb n σc
    | .none σc xc φc => fun s => CPre V f x t σc xc φc s ∧ rbM V K f x x.σ = .ok (none, σc)
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((KCells V x.S x.B x.x ∗
          KnotWords x.S x.lim x.φ x.e ∗ emp ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R))
    | .one .. => fun _ => SepProp.Satisfies (CMem V x R ra t x.x x.φ)
    | .get _ xc φc .. | .none _ xc φc => fun _ => SepProp.Satisfies (CMem V x R ra t xc φc)
  meas
    | .entry => fun _ => 3
    | .one .. => fun _ => 2
    | .get .. => fun _ => 1
    | .none .. => fun _ => 0

/-- A `wpS` goal at a weaker assertion. -/
theorem wpS_ent {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P P' : SepProp} (he : P ⊢ P') (h : wpS p Q E s (SepProp.Satisfies P')) : wpS p Q E s (SepProp.Satisfies P) :=
  wpS_conseq (fun _ hm => SepProp.Satisfies.mono he hm) h

section Facts

variable {V} {f : Nat} {x : KArgs V HD} {t s : MachineData} {σc : RState} {xc : KImg V} {φc : Nat}

/-- `r14` is the reduction state. -/
theorem S_eq (h : CPre V f x t σc xc φc s) : s.regs.r14.toBitVec = x.S := by
  obtain ⟨-, -, -, -, h14, -, -, hS, -⟩ := h; rw [h14]; exact hS

/-- `r15` is the arena. -/
theorem B_eq (h : CPre V f x t σc xc φc s) : s.regs.r15.toBitVec = x.B := by
  obtain ⟨-, -, -, -, -, h15, -, -, hB, -⟩ := h; rw [h15]; exact hB

theorem kacc (h : CPre V f x t σc xc φc s) : KAcc V x.S x.B xc := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h⟩ := h; exact h

theorem krep (h : CPre V f x t σc xc φc s) : KRep V x.fe xc σc := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := h; exact h

theorem depth (h : CPre V f x t σc xc φc s) : s.regs.r12.toBitVec.toNat = x.a.d := by
  obtain ⟨-, -, -, -, -, -, h, -⟩ := h; exact h

theorem fuel_f (h : CPre V f x t σc xc φc s) : φc ≤ f := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hφn, -, -, -, -, hΦ, -⟩ := h; exact Nat.le_trans hΦ hφn

theorem fuel_top (h : CPre V f x t σc xc φc s) : φc ≤ fuelTop := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hφt, -, -, -, hΦ, -⟩ := h; exact Nat.le_trans hΦ hφt

/-- The arena is readable. -/
theorem rdB (h : CPre V f x t σc xc φc s) : RdOK s.regs.r15.toBitVec (4 * xc.img.us.length) := by
  rw [B_eq h]; exact (kacc h).1.2.1

/-- The H area is readable. -/
theorem rdH (h : CPre V f x t σc xc φc s) : RdOK (s.regs.r14.toBitVec + 8192#64) (4 * xc.hs.length) := by
  rw [S_eq h]; exact (kacc h).2.2.2.1

/-- A slot of the H area is readable. -/
theorem rdSlot (h : CPre V f x t σc xc φc s) (j : Nat) (hj : j < xc.hs.length) (hj2 : j < 1000) :
    RdOK (s.regs.r14.toBitVec + BitVec.ofNat 64 (8192 + 4 * j)) 4 := by
  refine RdOK.within (rdH h) ?_
  have e : s.regs.r14.toBitVec + BitVec.ofNat 64 (8192 + 4 * j) - (s.regs.r14.toBitVec + 8192#64) =
      BitVec.ofNat 64 (4 * j) := by
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]; exact X86WP.bv_add_sub_cancel_left _ _
  rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]; lia

/-- The frame's three words and the return cell are readable. -/
theorem rdF (h : CPre V f x t σc xc φc s) : RdOK s.regs.rsp.toBitVec (24 + 8) := by
  obtain ⟨hsp24, -, -, -, -, -, -, -, -, -, hlim, harea, hlo, -⟩ := h
  have hsl : cStackSlack = 331776 := rfl
  obtain ⟨hr, -⟩ : StackAt 24 t.regs.rsp.toBitVec := harea.guard (by lia)
  rw [hsp24]; exact hr

end Facts

set_option maxHeartbeats 1000000 in
/-- **A call inside the frame**: a function in the knot form with a stack need of at most 65,536 bytes. The state after
the return has `rbx`, `rbp` and the frame's registers, and what holds inside the frame holds at the new image. -/
theorem call_go {β γ : Type} {regs : RState → β → MachineData → Prop} {res : γ → RState → MachineData → Prop}
    {nc : Nat} {m : β → EnvV → Bool → RM γ} {n : Nat} {fl : Int64} {aw : Width} {tgt : RelRegOrMem} {rest : Program}
    {Q : MachineData → Prop} {N f : Nat} {x : KArgs V HD} {R : SepProp} {ra : Int64} {t s : MachineData} {σc : RState}
    {xc : KImg V} {φc : Nat}
    (htgt : ∀ mm, SepProp.Satisfies (CMem V x R ra t xc φc) mm → ∀ pr,
      @TargetIs _ (.mk aw) tgt { s with dmem := mm } pr fl.toBitVec)
    (hc : (rmC V { regs := regs, res := res, need := nc } m n).Meets 0 fl) (a : β) (hnc : nc ≤ 65536)
    (hpre : CPre V f x t σc xc φc s) (hn : φc ≤ n) (hregs : regs σc a (callEntry s 0).noMem)
    (hret : ∀ (s2 : MachineData) (v : γ) (σ2 : RState) (x2 : KImg V) (φ2 : Nat),
      m a x.fe x.e σc = .ok (v, σ2) → res v σ2 s2.noMem → CPre V f x t σ2 x2 φ2 s2 →
      s2.regs.rbx = s.regs.rbx → s2.regs.rbp = s.regs.rbp → σc.store.Ext σ2.store →
      wpS rest Q (fun a s' => Runs a s' ((cuts V K f x R ra t).Tgt ((reduceByteC V K f).Outcome 0 x R ra t) N)) s2
        (SepProp.Satisfies (CMem V x R ra t x2 φ2))) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q
      (fun a s' => Runs a s' ((cuts V K f x R ra t).Tgt ((reduceByteC V K f).Outcome 0 x R ra t) N)) s
      (SepProp.Satisfies (CMem V x R ra t xc φc)) := by
  have h14' := S_eq hpre
  have h15' := B_eq hpre
  obtain ⟨hsp24, hdf, hkept, h13, h14, h15, hr12, hS, hB, hal, hlim, harea, hlo, hφn, hφt, hrep, hG, hX, hΦ, hX_pk,
    hacc⟩ := hpre
  have hsl : cStackSlack = 331776 := rfl
  have h32 : 32 ≤ t.regs.rsp.toBitVec.toNat := by lia
  have hareaC : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    rw [hsp24, sub24_8 _ h32]; exact harea.below (by lia)
  have halC : s.regs.rsp.toBitVec.toNat % 16 = 0 := by rw [hsp24]; exact sub24_al _ (by lia) hal
  have hneedC : x.lo.toNat + nc + 8 ≤ s.regs.rsp.toBitVec.toNat := by
    rw [hsp24, sub24_nat _ (by lia)]; lia
  refine ConLecheX86.F2.Prove.F7.wpS_callK V (F := FrameC ra t ∗ R) htgt hc (re V x xc σc φc a) ?hmem h14' h15' hregs
    hrep hn (Nat.le_trans hΦ hφt) hlo hneedC hacc trivial hareaC halC hdf ?hret ?hend
  case hmem =>
    show CMem V x R ra t xc φc ⊢ KAt V (re V x xc σc φc a) xc φc emp s.regs.rsp.toBitVec (FrameC ra t ∗ R)
    simp only [CMem, KAt, re]
    rw [hsp24]
    xent
  case hret =>
    intro s2 v σ2 x2 φ2 hm2 hres2 hrep2 hG2 hX2 hφ2 hpk2
    refine wpS_ent ?_ (hret (afterCall s s2) v σ2 x2 φ2 hm2 hres2
      ⟨hsp24, rfl, hkept, h13, h14, h15, hr12, hS, hB, hal, hlim, harea, hlo, hφn, hφt, hrep2, hG.trans hG2,
        hX.trans hX2, Nat.le_trans hφ2 hΦ, KPadsKept.trans hX hX2 hX_pk hpk2, hacc.of_geom hG2⟩ rfl rfl hX2)
    show KAt V (re V x xc σc φc a) x2 φ2 emp s.regs.rsp.toBitVec (FrameC ra t ∗ R) ⊢ CMem V x R ra t x2 φ2
    simp only [CMem, KAt, re]
    rw [hsp24]
    xent
  case hend =>
    intro ra' a' s'' hg hm'
    refine Runs.done (Or.inl (rmC.out_end_of V hg ?_ ?_ ?_ (any_drop hm' (by xent))))
    · simp only [callEntry, X86WP.set64_rsp]; exact h14
    · simp only [callEntry, X86WP.set64_rsp]; exact h15
    · simp only [Kept, callEntry]; exact hkept

/-- **The return**, from behind the three pops: the saved words and the return cell back into the stack area. -/
theorem ret3 {f : Nat} {x : KArgs V HD} {R : SepProp} {ra : Int64} {t s st : MachineData} {σc : RState} {xc : KImg V}
    {φc : Nat} (hpre : CPre V f x t σc xc φc s) (v : Option Handle)
    (hrsp : st.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 32#64) (hdf : st.df = false)
    (hbx : st.regs.rbx = t.regs.rbx) (hbp : st.regs.rbp = t.regs.rbp) (h12 : st.regs.r12 = t.regs.r12)
    (h13 : st.regs.r13 = s.regs.r13) (h14 : st.regs.r14 = s.regs.r14) (h15 : st.regs.r15 = s.regs.r15)
    (hkept : Kept t st) (hrun : rbM V K f x x.σ = .ok (v, σc)) (hres : resOH v σc st.noMem)
    (hm : st.dmem ⊨ CMem V x R ra t xc φc) :
    (reduceByteC V K f).Outcome 0 x R ra t ⟨st, ra⟩ := by
  obtain ⟨hsp24, -, -, k13, k14, k15, -, -, -, -, hlim, harea, hlo, -, -, hrep, hG, hX, hΦ, hX_pk, -⟩ := hpre
  have hsl : cStackSlack = 331776 := rfl
  have h24 : x.lo.toNat + 24 ≤ t.regs.rsp.toBitVec.toNat := by lia
  refine rmC.out_ret V v σc xc φc ?_ hdf ⟨hbx, hbp, h12, h13.trans k13, h14.trans k14, h15.trans k15⟩ hkept
    ⟨hrun, hres, hrep, hG, hX, hΦ, hX_pk⟩ ?_
  · rw [hrsp, hsp24]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  · refine Satisfies.mono ?_ hm
    show CMem V x R ra t xc φc ⊢ memRegion t.regs.rsp.toBitVec 8 ∗ ((KCells V x.S x.B xc ∗ KnotWords x.S x.lim φc x.e ∗
      emp ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R)
    rw [frame3 h24]
    simp only [CMem, FrameC]
    xent

set_option maxHeartbeats 1000000 in
/-- **The numeral's maker and the return**: the function's answer is the literal of the number in `rdi`. -/
theorem mk_go {kk : Nat} (hk : XInfixAt code kk) {nc : Nat} (hnc : nc ≤ 65536)
    (hmk : (mkNatLitK V nc).Meets 0 (Kraken.Labels.label! "st_mk_natlit"))
    {Q : MachineData → Prop} {N f : Nat} {x : KArgs V HD} {R : SepProp} {ra : Int64} {t s : MachineData} {σc : RState}
    {xc : KImg V} {φc : Nat} (hpre : CPre V f x t σc xc φc s) (v : Nat) (hdi : s.regs.rdi.toBitVec.toNat = v)
    (hM : ∀ r σ2, mkNatLitHF2 v σc = .ok (r, σ2) → rbM V K f x x.σ = .ok (some r, σ2)) :
    wpS (⸨prog|
        callq st_mk_natlit
        jmp reduce_byte__ret⸩) Q
      (fun a s' => Runs a s' ((cuts V K f x R ra t).Tgt ((reduceByteC V K f).Outcome 0 x R ra t) N)) s
      (SepProp.Satisfies (CMem V x R ra t xc φc)) := by
  refine call_go V K (by xtgt) hmk ⟨v⟩ hnc hpre (fuel_top hpre) hdi ?_
  intro s2 r σ2 x2 φ2 hm2 hres2 hpre2 _ _ _
  have hfr := rdF hpre2
  have hs24 := hpre2.1
  have hdf2 := hpre2.2.1
  have hkept2 := hpre2.2.2.1
  simp only [CMem, FrameC]
  rw [t_of_s hs24]
  xrun hk
  xend
  refine ret3 V K hpre2 (some r) (by first | rfl | (simp only; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))) hdf2 rfl rfl rfl rfl rfl rfl hkept2
    (hM r σ2 hm2) hres2 ?_
  simp only [CMem, FrameC]
  rw [t_of_s hs24, off24_8, off24_16, BitVec.add_sub_cancel]
  xsep hm

set_option maxHeartbeats 1000000 in
/-- **The label `reduce_byte__none`**: the answer 0. -/
theorem r_none {kk : Nat} (hk : XInfixAt code kk) (f : Nat) (x : KArgs V HD) (R : SepProp) (ra : Int64)
    (t : MachineData) (σc : RState) (xc : KImg V) (φc : Nat) :
    (cuts V K f x R ra t).Region ((reduceByteC V K f).Outcome 0 x R ra t) (.none σc xc φc) := by
  xenter hk
  obtain ⟨hpre2, hM⟩ := hpre
  have hfr := rdF hpre2
  have hs24 := hpre2.1
  have hdf2 := hpre2.2.1
  have hkept2 := hpre2.2.2.1
  simp only [CMem, FrameC]
  rw [t_of_s hs24]
  xrun hk
  xend
  refine ret3 V K hpre2 none (by first | rfl | (simp only; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))) hdf2 rfl rfl rfl rfl rfl rfl hkept2 hM rfl ?_
  simp only [CMem, FrameC]
  rw [t_of_s hs24, off24_8, off24_16, BitVec.add_sub_cancel]
  xsep hm

end Region
end
end ConLecheX86.F2.Prove.F7.ReduceByte
