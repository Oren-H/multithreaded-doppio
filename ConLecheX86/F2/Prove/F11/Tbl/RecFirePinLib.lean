import ConLecheX86.F2.Prove.F11.Tbl.RecFireCuts
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tbl.Code
import ConLecheX86.F2.Prove.F11.Tbl.Contracts
import ConLecheX86.F2.Prove.F11.Tbl.RecFireModel
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11
open_if_ns ConLecheX86.Prove.F11.G2
open_if_ns ConLecheX86.F2.Prove.F11.G2
open ConLecheX86.Prove.F11.Leaf (u32s LiveNm)

namespace ConLecheX86.F2.Prove.F11.Tbl.RecFire
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Tbl ConLecheX86.Prove.F11.Tbl.RecFire

open ConLecheX86.F2.Prove.F11.Tbl.RecFireCode (code)

/-! ## Heap lemmas -/

theorem pin_sat_ex {α : Sort _} {P : α → SepProp} {m : Mem 64} : (m ⊨ ∃∗ x, P x) ↔ ∃ x, m ⊨ P x :=
  ⟨fun ⟨h, ⟨x, hx⟩, hk⟩ => ⟨x, h, hx, hk⟩, fun ⟨x, h, hx, hk⟩ => ⟨h, ⟨x, hx⟩, hk⟩⟩

/-- Two owned regions that meet are one. -/
theorem pin_join {a b : BitVec 64} {an c : Nat} (ha : a.toNat = an) (h1 : an ≤ b.toNat) (h2 : b.toNat ≤ c)
    (hc : c ≤ 2 ^ 64) :
    memRegion a (b.toNat - an) ∗ memRegion b (c - b.toNat) = memRegion a (c - an) := by
  have hb := b.isLt
  rw [show c - an = (b.toNat - an) + (c - b.toNat) by omega, memRegion_split _ _ _ (by omega)]
  congr 2
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

/-- Four bytes are one u32 cell. -/
theorem pin_region4 (a : BitVec 64) : memRegion a 4 ⊢ ∃∗ v : BitVec 32, a ↦₃₂ v := by
  rw [memRegion_eq_bytes (by decide)]
  intro h hh
  obtain ⟨bs, hb⟩ := hh
  dsimp only at hb
  rw [pure_sepConj] at hb
  obtain ⟨hl, hp⟩ := hb
  match bs, hl with
  | [b0, b1, b2, b3], _ =>
    refine ⟨b3 ++ b2 ++ b1 ++ b0, ?_⟩
    show (a ↦₃₂ (b3 ++ b2 ++ b1 ++ b0)).holds h
    rw [← pointsToBytes4_eq_pointsTo32]
    exact hp

/-- A list of u32 cells is its bytes. -/
theorem pin_w32_region (A : BitVec 64) (hs : List (BitVec 32)) (hb : 4 * hs.length ≤ 2 ^ 64) :
    X86WP.Heap.pointsToWords32 A hs ⊢ memRegion A (4 * hs.length) := by
  induction hs generalizing A with
  | nil => rw [X86WP.Heap.pointsToWords32_nil, List.length_nil, Nat.mul_zero, memRegion_zero]; exact entails_refl _
  | cons v vs ih =>
    rw [X86WP.Heap.pointsToWords32_cons, List.length_cons, show 4 * (vs.length + 1) = 4 + 4 * vs.length by omega,
      memRegion_split _ _ _ (by simp only [List.length_cons] at hb; omega)]
    refine sepConj_mono ?_ (ih _ (by simp only [List.length_cons] at hb; omega))
    have := pointsToBytes_memRegion A [v.extractLsb' 0 8, v.extractLsb' 8 8, v.extractLsb' 16 8, v.extractLsb' 24 8]
    rw [← pointsTo32_eq] at this
    exact this

/-- `4 n` owned bytes are `n` u32 cells. -/
theorem pin_region_w32 (n : Nat) : ∀ (a : BitVec 64), 4 * n ≤ 2 ^ 64 →
    memRegion a (4 * n) ⊢ ∃∗ y : {ws : List (BitVec 32) // ws.length = n}, X86WP.Heap.pointsToWords32 a y.1 := by
  induction n with
  | zero =>
    intro a _
    rw [Nat.mul_zero, memRegion_zero]
    intro h hh
    exact ⟨⟨[], rfl⟩, hh⟩
  | succ n ih =>
    intro a hn
    rw [show 4 * (n + 1) = 4 + 4 * n by omega, memRegion_split _ _ _ (by omega)]
    intro h hh
    obtain ⟨h1, h2, hd, hu, h1v, h2v⟩ := hh
    obtain ⟨v, hv⟩ := pin_region4 a h1 h1v
    obtain ⟨⟨ws, hwl⟩, hw⟩ := ih (a + BitVec.ofNat 64 4) (by omega) h2 h2v
    refine ⟨⟨v :: ws, by simp [hwl]⟩, ?_⟩
    show (X86WP.Heap.pointsToWords32 a (v :: ws)).holds h
    rw [X86WP.Heap.pointsToWords32_cons]
    exact ⟨h1, h2, hd, hu, hv, hw⟩

/-- `4 n` owned bytes are `n` u32 cells, as an equation. -/
theorem pin_region_eq (a : BitVec 64) (n : Nat) (hn : 4 * n ≤ 2 ^ 64) :
    memRegion a (4 * n) = ∃∗ y : {ws : List (BitVec 32) // ws.length = n}, X86WP.Heap.pointsToWords32 a y.1 := by
  ext h
  constructor
  · exact pin_region_w32 n a hn h
  · rintro ⟨⟨ws, hwl⟩, hw⟩
    have := pin_w32_region a ws (by rw [hwl]; exact hn) h hw
    rwa [hwl] at this

/-- The free room from the copy's buffer `buf`: the copy's `n` bytes, its pad to `round8 n`, the callees' growth up to
`rt`, the free room from `rt`. -/
theorem pin_split4 {buf rt rl : BitVec 64} {n : Nat} (h1 : buf.toNat + round8 n ≤ rt.toNat)
    (h2 : rt.toNat ≤ rl.toNat) :
    memRegion buf (rl.toNat - buf.toNat) = memRegion buf n ∗ (memRegion (buf + BitVec.ofNat 64 n) (round8 n - n) ∗
      (memRegion (buf + BitVec.ofNat 64 (round8 n)) (rt.toNat - (buf.toNat + round8 n)) ∗
        memRegion rt (rl.toNat - rt.toNat))) := by
  have hl := rl.isLt
  have hr : n ≤ round8 n := by unfold round8; omega
  have hb2 : (buf + BitVec.ofNat 64 (round8 n)).toNat = buf.toNat + round8 n := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [← pin_join (a := buf) (b := rt) rfl (by omega) h2 (by omega)]
  rw [← pin_join (a := buf + BitVec.ofNat 64 (round8 n)) (b := rt) hb2 h1 (Nat.le_refl _) (by omega)]
  have e1 : rt.toNat - buf.toNat = round8 n + (rt.toNat - (buf.toNat + round8 n)) := by omega
  rw [e1, memRegion_split _ _ _ (by omega), show round8 n = n + (round8 n - n) by omega,
    memRegion_split _ n _ (by omega), ← show round8 n = n + (round8 n - n) by omega]
  simp only [sepConj_assoc, Nat.sub_self, memRegion_zero, sepConj_emp]

theorem pin_racc_mono [XHost] {S rt rt' rl : BitVec 64} (h : IbRoomAcc S rt rl) (h1 : rt.toNat ≤ rt'.toNat)
    (h2 : rt'.toNat ≤ rl.toNat) : IbRoomAcc S rt' rl := by
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.within ?_⟩
  have := rt.isLt; have := rt'.isLt
  simp only [BitVec.toNat_sub]
  omega

/-- Bit 2 of a word. -/
theorem pin_and4 (p : BitVec 64) : (p &&& 4#64).toNat = p.toNat / 4 % 2 * 4 := by
  rw [BitVec.toNat_and, show (4#64 : BitVec 64).toNat = (2 ^ 1 - 1) <<< 2 by decide,
    ConLecheX86.Prove.Store.and_mask]

theorem pin_fb (nlev np : Nat) :
    fbOf nlev np = 8 * ((nlev + nlev % 2 + 1 + np + 3) / 2) := by
  unfold fbOf; congr 1; omega

end ConLecheX86.F2.Prove.F11.Tbl.RecFire
