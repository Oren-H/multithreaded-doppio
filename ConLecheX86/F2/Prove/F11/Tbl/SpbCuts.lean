import ConLecheX86.F2.Prove.F11.Tbl.SpbModel
import ConLecheX86.F2.Prove.F11.Tbl.Contracts
import ConLecheX86.F2.Prove.F11.Tbl.Code
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.KArm
import X86WP.Loop.Tactic
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.F11.InstPisWith
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.Prove.F11.G2 ConLecheX86.Prove.F11.Tbl
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G2 ConLecheX86.F2.Prove.F11.Tbl
open ConLecheX86.Prove.F11.Leaf (u32s LiveNm)

namespace ConLecheX86.F2.Prove.F11.Tbl.Spb
open_if_ns ConLecheX86.Prove

/-! ## Owned bytes as u32 cells -/

theorem bytesW_W32_surj (bs : List (BitVec 8)) (hl : bs.length = 4) :
    ∃ v : BitVec 32, bytesW .W32 v = bs := by
  refine ⟨BitVec.ofInt 32 (Int.ofBytes (bs.map UInt8.ofBitVec)), ?_⟩
  have hb := Int.toBytes_bmod_ofBytes 4 (bs.map UInt8.ofBitVec) (by simp [hl])
  simp only [bytesW, Width.bytes, Width.bits, BitVec.toInt_ofInt]
  rw [show (2 : Nat) ^ 32 = 256 ^ 4 by decide, hb]
  simp [List.map_map, Function.comp_def]

theorem memRegion_four (a : BitVec 64) : memRegion a 4 = (∃∗ v : BitVec 32, a ↦₃₂ v) := by
  rw [memRegion_eq_bytes (by decide)]
  ext h
  constructor
  · rintro ⟨bs, hb⟩
    dsimp only at hb
    rw [pure_sepConj] at hb
    obtain ⟨v, hv⟩ := bytesW_W32_surj bs hb.1
    refine ⟨v, ?_⟩
    show (a ↦₃₂ v).holds h
    have e : (a ↦₃₂ v) = (a ↦ₛ bytesW .W32 v) := ptsW_eq .W32 a v
    rw [e, hv]; exact hb.2
  · rintro ⟨v, hv⟩
    refine ⟨bytesW .W32 v, ?_⟩
    dsimp only at hv ⊢
    rw [pure_sepConj]
    have e : (a ↦₃₂ v) = (a ↦ₛ bytesW .W32 v) := ptsW_eq .W32 a v
    rw [e] at hv
    exact ⟨bytesW_length .W32 v, hv⟩

theorem words32_region (a : BitVec 64) (cs : List (BitVec 32)) (hb : 4 * cs.length ≤ 2 ^ 64) :
    X86WP.Heap.pointsToWords32 a cs ⊢ memRegion a (4 * cs.length) := by
  induction cs generalizing a with
  | nil => rw [pointsToWords32_nil, List.length_nil, Nat.mul_zero, memRegion_zero]; exact entails_refl _
  | cons v vs ih =>
    rw [pointsToWords32_cons, List.length_cons, show 4 * (vs.length + 1) = 4 + 4 * vs.length by lia,
      memRegion_split _ _ _ (by simp only [List.length_cons] at hb; lia)]
    refine sepConj_mono ?_ (ih _ (by simp only [List.length_cons] at hb; lia))
    rw [memRegion_four]
    exact sepExists_intro v

theorem region_words32 (a : BitVec 64) (n : Nat) (hb : 4 * n ≤ 2 ^ 64) :
    memRegion a (4 * n) ⊢ ∃∗ cs : List (BitVec 32), ⌜cs.length = n⌝ ∗ X86WP.Heap.pointsToWords32 a cs := by
  induction n generalizing a with
  | zero =>
    rw [Nat.mul_zero, memRegion_zero]
    exact Entails.sepExists_right [] (Entails.pure_right rfl (entails_refl _))
  | succ n ih =>
    rw [show 4 * (n + 1) = 4 + 4 * n by lia, memRegion_split _ _ _ (by lia), memRegion_four]
    intro h hh
    obtain ⟨h1, h2, hd, rfl, ⟨v, hv⟩, h2'⟩ := hh
    obtain ⟨cs, hcs⟩ := ih (a + BitVec.ofNat 64 4) (by lia) h2 h2'
    dsimp only at hcs hv
    rw [pure_sepConj] at hcs
    refine ⟨v :: cs, ?_⟩
    show (⌜(v :: cs).length = n + 1⌝ ∗ X86WP.Heap.pointsToWords32 a (v :: cs)).holds (h1.union h2)
    rw [pure_sepConj]
    exact ⟨by rw [List.length_cons, hcs.1], ⟨h1, h2, hd, rfl, hv, hcs.2⟩⟩

theorem sat_exists {α : Sort _} {P : α → SepProp} {m : Mem 64} (h : m ⊨ sepExists P) : ∃ x, m ⊨ P x := by
  obtain ⟨hh, ⟨x, hx⟩, hk⟩ := h
  exact ⟨x, hh, hx, hk⟩

/-- `m ⊨ anyHeap ∗ R` from `h : m ⊨ A₁ ∗ (A₂ ∗ (… ∗ R))`. -/
syntax "xdropS " term : tactic
macro_rules
  | `(tactic| xdropS $h) => `(tactic|
      (have h0 := ConLecheX86.Prove.F7.any_frame $h
       repeat (first
         | with_reducible exact h0
         | replace h0 := ConLecheX86.Prove.F7.any_absorb h0)))

variable [XHost]

/-- **Owned bytes opened as `n` u32 cells** in the precondition of a `wpS`. -/
theorem wpS_open32 {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P F : SepProp} {a : BitVec 64} {n : Nat} (hn : 4 * n ≤ 2 ^ 64) (hP : P ⊢ memRegion a (4 * n) ∗ F)
    (h : ∀ cs : List (BitVec 32), cs.length = n →
      wpS p Q E s (Satisfies (X86WP.Heap.pointsToWords32 a cs ∗ F))) :
    wpS p Q E s (Satisfies P) := by
  intro m hm
  have hm1 := Satisfies.mono (entails_trans hP (sepConj_mono_left (region_words32 a n hn))) hm
  rw [sepExists_sepConj_left] at hm1
  obtain ⟨cs, hcs⟩ := sat_exists hm1
  rw [sepConj_assoc, pure_sepConj] at hcs
  obtain ⟨hh, ⟨hl, hx⟩, hk⟩ := hcs
  exact h cs hl m ⟨hh, hx, hk⟩

/-- **The first `4 n` of `m` owned bytes opened as `n` u32 cells**, the rest kept. -/
theorem wpS_open32p {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P F : SepProp} {a : BitVec 64} {n m : Nat} (h4 : 4 * n ≤ m) (hm : m ≤ 2 ^ 64) (hP : P ⊢ memRegion a m ∗ F)
    (h : ∀ cs : List (BitVec 32), cs.length = n →
      wpS p Q E s (Satisfies (X86WP.Heap.pointsToWords32 a cs ∗
        (memRegion (a + BitVec.ofNat 64 (4 * n)) (m - 4 * n) ∗ F)))) :
    wpS p Q E s (Satisfies P) := by
  have e : memRegion a m = memRegion a (4 * n) ∗ memRegion (a + BitVec.ofNat 64 (4 * n)) (m - 4 * n) := by
    rw [← memRegion_split _ _ _ (by lia), Nat.add_sub_cancel' h4]
  rw [e, sepConj_assoc] at hP
  exact wpS_open32 (by lia) hP h

omit [XHost] in
/-- The room's used part: the strip's bytes, the value buffer, the pad up to the top after `ib_alloc`. -/
theorem room_join {r0 V r2 : BitVec 64} {cs : List (BitVec 32)} {n : Nat} (hl : cs.length = n)
    (h1 : r0.toNat ≤ V.toNat) (h2 : V.toNat + 4 * n ≤ r2.toNat) :
    memRegion r0 (V.toNat - r0.toNat) ∗ (X86WP.Heap.pointsToWords32 V cs ∗
      memRegion (V + BitVec.ofNat 64 (4 * n)) (r2.toNat - V.toNat - 4 * n)) ⊢
      memRegion r0 (r2.toNat - r0.toNat) := by
  have hr2 := r2.isLt
  refine entails_trans (sepConj_mono_right (sepConj_mono_left (words32_region V cs (by lia)))) ?_
  rw [hl, ← memRegion_split _ _ _ (by lia), show 4 * n + (r2.toNat - V.toNat - 4 * n) = r2.toNat - V.toNat by lia,
    junk_join h1 (by lia)]
  exact entails_refl _

omit [XHost] in
/-- **The stack area at the frame of seven words** (`[r, r + 56)`, `r` the loop's `rsp`, `r + 56` the entry's). -/
theorem frame7s {lo r : BitVec 64} (h : lo.toNat + 56 ≤ (r + 56#64).toNat) :
    memRegion lo ((r + 56#64).toNat - lo.toNat) = memRegion r 8 ∗ (memRegion (r + 8#64) 8 ∗
      (memRegion (r + 16#64) 8 ∗ (memRegion (r + 24#64) 8 ∗ (memRegion (r + 32#64) 8 ∗
        (memRegion (r + 40#64) 8 ∗ (memRegion (r + 48#64) 8 ∗ memRegion lo (r.toNat - lo.toNat))))))) := by
  have hr := r.isLt
  have h56 : (r + 56#64).toNat = r.toNat + 56 := by
    rw [BitVec.toNat_add] at h ⊢
    simp only [BitVec.toNat_ofNat] at h ⊢
    lia
  rw [memRegion_split_below (n := 56) h]
  have e0 : r + 56#64 - BitVec.ofNat 64 56 = r := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e1 : (r + 56#64).toNat - 56 - lo.toNat = r.toNat - lo.toNat := by lia
  rw [e0, e1]
  rw [show (56 : Nat) = 8 + 48 from rfl, memRegion_split r 8 48 (by decide),
    show (48 : Nat) = 8 + 40 from rfl, memRegion_split _ 8 40 (by decide),
    show (40 : Nat) = 8 + 32 from rfl, memRegion_split _ 8 32 (by decide),
    show (32 : Nat) = 8 + 24 from rfl, memRegion_split _ 8 24 (by decide),
    show (24 : Nat) = 8 + 16 from rfl, memRegion_split _ 8 16 (by decide),
    show (16 : Nat) = 8 + 8 from rfl, memRegion_split _ 8 8 (by decide)]
  have a1 : r + BitVec.ofNat 64 8 = r + 8#64 := rfl
  have a2 : r + 8#64 + BitVec.ofNat 64 8 = r + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a3 : r + 16#64 + BitVec.ofNat 64 8 = r + 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a4 : r + 24#64 + BitVec.ofNat 64 8 = r + 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a5 : r + 32#64 + BitVec.ofNat 64 8 = r + 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a6 : r + 40#64 + BitVec.ofNat 64 8 = r + 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [a1, a2, a3, a4, a5, a6]
  simp only [sepConj_assoc]

omit [XHost] in
/-- The same seven words from the entry's `rsp` `r`. -/
theorem frame7 {lo r : BitVec 64} (h : lo.toNat + 56 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 56#64) 8 ∗ (memRegion (r - 48#64) 8 ∗
      (memRegion (r - 40#64) 8 ∗ (memRegion (r - 32#64) 8 ∗ (memRegion (r - 24#64) 8 ∗
        (memRegion (r - 16#64) 8 ∗ (memRegion (r - 8#64) 8 ∗ memRegion lo ((r - 56#64).toNat - lo.toNat))))))) := by
  have e : r - 56#64 + 56#64 = r := BitVec.sub_add_cancel _ _
  have := frame7s (lo := lo) (r := r - 56#64) (by rw [e]; exact h)
  rw [e] at this
  rw [this]
  have a1 : r - 56#64 + 8#64 = r - 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a2 : r - 56#64 + 16#64 = r - 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a3 : r - 56#64 + 24#64 = r - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a4 : r - 56#64 + 32#64 = r - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a5 : r - 56#64 + 40#64 = r - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a6 : r - 56#64 + 48#64 = r - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [a1, a2, a3, a4, a5, a6]

/-! ## The cut table -/

variable (T : TierI)

/-- The ghost of a loop head. -/
structure G where
  k : Nat
  σ : RState
  x : KImg T.V
  φ : Nat
  V : BitVec 64
  rt2 : BitVec 64
  h : Handle
  vs : List Handle
  bs : List Handle
  cv : List (BitVec 32)
  cd : List (BitVec 32)

inductive Cut | entry | ps (g : G T) | f (g : G T)

/-- What holds at both loop heads (registers and ghost). -/
def LRegs (nd : Nat) (a : IArgs T SpbA) (t s : MachineData) (g : G T) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 56#64 ∧
    (s.regs.rbx.toBitVec.setWidth 32).toNat = a.a.T ∧ s.regs.rbp.toBitVec = g.V ∧
    s.regs.r12.toBitVec = a.a.dst ∧ s.regs.r13.toBitVec.toNat = g.h ∧ s.regs.r14 = t.regs.r14 ∧
    s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
    t.regs.r14.toBitVec = a.S ∧ t.regs.r15.toBitVec = a.B ∧
    (∃ s0 : MachineData, s0.regs.rsp = t.regs.rsp ∧ (spbC T nd).args a s0 ∧ (spbC T nd).acc a s0) ∧
    t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
    KRep T.V a.fe g.x g.σ ∧ IGeom T a.x g.x ∧ KAcc T.V a.S a.B g.x ∧ a.σ.store.Ext g.σ.store ∧ g.φ ≤ a.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store g.σ.store a.x.img g.x.img ∧
    a.rt.toNat ≤ g.V.toNat ∧ g.V.toNat + round8 (4 * (a.a.nP + a.a.nF)) = g.rt2.toNat ∧ IbRoomOK a.rb g.rt2 a.rl ∧
    g.vs.length + g.cv.length = a.a.nP + a.a.nF ∧ g.bs.length + g.cd.length = a.a.nF ∧
    LiveE g.σ.store g.h ∧ (∀ v ∈ g.vs, LiveE g.σ.store v) ∧ (∀ b ∈ g.bs, LiveE g.σ.store b) ∧ g.x.env = a.x.env

/-- The memory at both loop heads. -/
def LMem (a : IArgs T SpbA) (R : SepProp) (ra : Int64) (t : MachineData) (g : G T) (s : MachineData) : SepProp :=
  ((s.regs.rsp.toBitVec + 56#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 48#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ t.regs.r13.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ BitVec.ofNat 64 g.k) ∗
    ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ BitVec.ofNat 64 a.a.nF) ∗
    (s.regs.rsp.toBitVec ↦₆₄ BitVec.ofNat 64 a.a.nP) ∗
    KCells T.V a.S a.B g.x ∗ KnotWords a.S a.lim g.φ false ∗ IbRoom a.S a.rb g.rt2 a.rl ∗
    X86WP.Heap.pointsToWords32 g.V (u32s g.vs ++ g.cv) ∗
    X86WP.Heap.pointsToWords32 a.a.dst (u32s g.bs ++ g.cd) ∗
    memRegion a.rt (g.V.toNat - a.rt.toNat) ∗
    memRegion (g.V + BitVec.ofNat 64 (4 * (a.a.nP + a.a.nF))) (g.rt2.toNat - g.V.toNat - 4 * (a.a.nP + a.a.nF)) ∗
    memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R

def cuts2 (nd : Nat) (a : IArgs T SpbA) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (Cut T) where
  lab
    | .entry => "ib_struct_proj_bodies"
    | .ps _ => "ib_struct_proj_bodies__ps"
    | .f _ => "ib_struct_proj_bodies__f"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (spbC T nd).args a s ∧ (spbC T nd).acc a s
    | .ps g => fun s => LRegs T nd a t s g ∧ g.k ≤ a.a.nP ∧ g.vs.length = g.k ∧ g.bs = [] ∧
        DonePs T.I a.a.T a.a.nP a.a.nF a.a.cty a.σ g.h g.k g.σ g.vs
    | .f g => fun s => LRegs T nd a t s g ∧ g.k ≤ a.a.nF ∧ g.vs.length = a.a.nP + g.k ∧ g.bs.length = g.k ∧
        DoneF T.I a.a.T a.a.nP a.a.nF a.a.cty a.σ g.k g.σ g.vs g.bs g.h
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        ((KCells T.V a.S a.B a.x ∗ KnotWords a.S a.lim a.φ false ∗ IbRoom a.S a.rb a.rt a.rl ∗
          memRegion a.a.dst (4 * a.a.nF) ∗ memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat)) ∗ R))
    | .ps g => fun s => SepProp.Satisfies (LMem T a R ra t g s)
    | .f g => fun s => SepProp.Satisfies (LMem T a R ra t g s)
  meas
    | .entry => fun _ => 2 ^ 64
    | .ps g => fun _ => a.a.nF + 1 + (a.a.nP - g.k)
    | .f g => fun _ => a.a.nF - g.k

end ConLecheX86.F2.Prove.F11.Tbl.Spb
