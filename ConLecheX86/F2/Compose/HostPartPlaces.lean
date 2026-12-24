import ConLecheX86.F2.Compose.HostT2
import ConLecheX86.F2.Compose.Placed

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Prove.F9.ClCheck (Wof Lof padOf)
open ConLecheX86.F2.Prove.F9.ClCheck.ELM (ElOK mapOf mapOf_is)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap full small)
open ConLecheX86.F2.Model.Layout (EL_UNIT_SHIFT W_SMALL_MIN)
open ConLecheX86.F2.Compose.HostT (toNat_add_ofNat)

namespace ConLecheX86.F2.Compose.HostT2

/-- One block ends before the other begins. -/
def Two (r s : Nat × Nat) : Prop := r.1 + r.2 ≤ s.1 ∨ s.1 + s.2 ≤ r.1

/-- **The blocks of `freeRanges` lie in the work region and beside the five.** -/
theorem free_apart {a : CallArgs} (hok : ElOK a) : ∀ r ∈ freeRanges a, r.1 + r.2 ≤ Lof a ∧ Two r ((mapOf a).decl, 32 * (mapOf a).cDecl) ∧ Two r ((mapOf a).block, 8 * (mapOf a).cBlock) ∧
    Two r ((mapOf a).order, 4 * (mapOf a).cDecl) ∧ Two r ((mapOf a).arena, 2 ^ EL_UNIT_SHIFT * (mapOf a).arenaLimit) ∧ Two r (8192, 2482176) := by
  have hL : W_SMALL_MIN ≤ Lof a := hok
  have hlb := limb_bound hok
  have hib := ib_bound hok
  have hrm := room_bound hok
  unfold freeRanges
  rw [ConLecheX86.F2.Compose.ValueM.mapAtOf_M hok] at hlb hib hrm ⊢
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases mapOf_is hok with ⟨hf, -⟩ | ⟨hf, -, -⟩
  · rw [hf] at hr hlb hib hrm ⊢
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      refine ⟨by first | exact hlb | exact hib | exact hrm | exact Nat.le_trans (by decide) hL, ?_, ?_, ?_, ?_, ?_⟩ <;> (unfold Two; decide)
  · rw [hf] at hr hlb hib hrm ⊢
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      refine ⟨by first | exact hlb | exact hib | exact hrm | exact Nat.le_trans (by decide) hL, ?_, ?_, ?_, ?_, ?_⟩ <;> (unfold Two; simp only [small]; first | exact Or.inl (by decide) | exact Or.inr (by decide) | exact Or.inr (Nat.le_trans (by decide) (Nat.le_add_right _ _)) | exact Or.inr (Nat.le_refl _))

/-- A byte of the one block of the work region is no byte of the other. -/
theorem two_not {a : CallArgs} (hS : ConLecheX86.Check.SliceOk a.work a.wlen) {o1 n1 o2 n2 n : Nat} (hd : Two (o1, n1) (o2, n2)) (h1 : o1 + n1 ≤ Lof a) (h2 : o2 + n2 ≤ Lof a) (hn : n ≤ n2) {j : Nat} (hj : j < n1) :
    ¬ InList (Wof a + BitVec.ofNat 64 o2) n (Wof a + BitVec.ofNat 64 (o1 + j)) := by
  rintro ⟨i, hi, e⟩
  have hw : Lof a ≤ 2 ^ 64 := by
    have hS' : a.work.toNat + a.wlen ≤ 2 ^ 64 := hS
    show a.wlen - (padOf a.work).toNat ≤ 2 ^ 64
    lia
  generalize Wof a = w at e
  rw [BitVec.add_assoc] at e
  have e2 := congrArg BitVec.toNat (BitVec.add_right_inj w |>.mp e)
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at e2
  unfold Two at hd
  dsimp only at hd
  lia

/-- **A part that holds every byte beside the five blocks holds the blocks that no cell holds.** -/
theorem freeQ_placed {a : CallArgs} {Q : Nat → Prop} (hok : ElOK a) (hS : ConLecheX86.Check.SliceOk a.work a.wlen) {db bb ob : BitVec 64} {ndw nbw nos nus nhs : Nat} (hp : Placed a db ndw bb nbw ob nos nus nhs)
    (hQ : ∀ x : BitVec 64, ¬ InList db (8 * ndw) x → ¬ InList bb (8 * nbw) x → ¬ InList (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) (4 * nus) x →
      ¬ InList (Wof a + 8192#64) (4 * nhs) x → ¬ InList ob (4 * nos) x → Q x.toNat) : FreeQ a Q := by
  intro r hr j hj
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := free_apart hok r hr
  have hM := (mapOf_is hok).ok
  have ins : ∀ s ∈ ConLecheX86.F2.Prove.F0.LayoutMap.areas (mapOf a), s.1 + s.2 ≤ Lof a := fun s hs => Nat.le_trans (hM.inside s hs) hM.endB_le
  have i1 := ins ((mapOf a).decl, 32 * (mapOf a).cDecl) (by simp only [ConLecheX86.F2.Prove.F0.LayoutMap.areas, ConLecheX86.F2.Prove.F0.LayoutMap.fixedAreas, List.mem_append, List.mem_cons, true_or, or_true])
  have i2 := ins ((mapOf a).block, 8 * (mapOf a).cBlock) (by simp only [ConLecheX86.F2.Prove.F0.LayoutMap.areas, ConLecheX86.F2.Prove.F0.LayoutMap.fixedAreas, List.mem_append, List.mem_cons, true_or, or_true])
  have i3 := ins ((mapOf a).order, 4 * (mapOf a).cDecl) (by simp only [ConLecheX86.F2.Prove.F0.LayoutMap.areas, ConLecheX86.F2.Prove.F0.LayoutMap.fixedAreas, List.mem_append, List.mem_cons, true_or, or_true])
  have i4 := ins ((mapOf a).arena, 2 ^ EL_UNIT_SHIFT * (mapOf a).arenaLimit) (by simp only [ConLecheX86.F2.Prove.F0.LayoutMap.areas, ConLecheX86.F2.Prove.F0.LayoutMap.topAreas, List.mem_append, List.mem_cons, true_or, or_true])
  have i5 : 8192 + 2482176 ≤ Lof a := Nat.le_trans (by decide) (show W_SMALL_MIN ≤ Lof a from hok)
  have hx := hQ (Wof a + BitVec.ofNat 64 (r.1 + j)) (hp.db ▸ two_not hS h1 h0 i1 hp.dlen hj) (hp.bb ▸ two_not hS h2 h0 i2 hp.blen hj) (two_not hS h4 h0 i4 hp.ulen hj)
    (two_not hS h5 h0 i5 (by have := hp.hlen; lia) hj) (hp.ob ▸ two_not hS h3 h0 i3 hp.olen hj)
  rwa [toNat_add_ofNat] at hx

end ConLecheX86.F2.Compose.HostT2
