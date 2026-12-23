import ConLecheX86.Prove.F11.G4.Part144.MtRConclB
import ConLecheX86.Prove.F11.G4.P2Lemmas
import ConLecheX86.Prove.F11.G4.PiecesCode
import ConLecheX86.Prove.F11.G4.P1Spec
import ConLecheX86.Prove.F11.G4.Calls
import ConLecheX86.Prove.F11.KCallees
import ConLecheX86.Prove.F11.TierCall
import ConLecheX86.Prove.F11.TierLend
import ConLecheX86.Prove.F11.G4.P5Lend
import ConLecheX86Text.F11Gen1
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import ConLecheX86.Prove.F7.Whnf
import X86WP.Heap.Words
import ConLecheX86.Prove.F11.DreadSlotsModel

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.G4.Part144.ConclC

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.P6
open ConLecheX86.Prove.F11.G4.Part144.MinorTy
open ConLecheX86.Prove.F11.G4.Part144.Mt
open ConLecheX86.Prove.F11.G4.Part144.ConclB

variable (T : TierI) [XHost]

/-- **The exit's measure drops**: `cp1` at `j = 0` against the region's own measure. -/
theorem cp1_meas_lt (nF l : Nat) : (nF - 0) + l + 2 < nF + l + 3 := by omega

theorem cc_recsUpto_length_le (x : ClassCtor) (n : Nat) : (recsUpto x n).length ≤ n := by
  have h : (recsUpto x n).length ≤ (List.range n).length := by
    unfold recsUpto
    first
      | exact List.length_filterMap_le ..
      | exact List.length_filterMap_le _ _
      | exact Nat.le_trans (List.length_filterMap_le ..) (Nat.le_refl _)
  rw [List.length_range] at h
  exact h

/-- **The room above the array is what the `cp1` cut calls the padding.** With the array's base `allA` and the
room's new top `rt'` as `ib_alloc` leaves them, the cut's two memory factors at `j = 0` are exactly the bytes
the allocator handed out. This is `cb_alloc_all` with the allocation size written as the cut writes it. -/
theorem alloc_all_at (allA : BitVec 64) (nF l : Nat) {rt' : BitVec 64}
    (hrt : rt'.toNat = allA.toNat + round8 (4 * (nF + l)))
    (hw : allA.toNat + round8 (4 * (nF + l)) < 2 ^ 64) :
    memRegion allA (round8 (4 * (nF + l))) ⊢
      (IbList allA (u32s ([] : List Handle)) ∗
          memRegion (allA + BitVec.ofNat 64 (4 * 0)) (4 * (nF + l) - 4 * 0)) ∗
        memRegion (allA + BitVec.ofNat 64 (4 * (nF + l)))
          (rt'.toNat - (allA.toNat + 4 * (nF + l))) :=
  cb_alloc_all allA (4 * (nF + l)) hrt hw

theorem take_zero_bs (bs : List Handle) : u32s (bs.take 0) = u32s ([] : List Handle) := by
  rw [List.take_zero]

omit [XHost] T in
/-- The four scratch slots `56 .. 80(%rsp)` as four regions at their own addresses. -/
theorem slots4 (r : BitVec 64) :
    cellsDown (r + 56#64) 4 =
      (memRegion (r + 56#64) 8 ∗ (memRegion (r + 64#64) 8 ∗ (memRegion (r + 72#64) 8 ∗
        memRegion (r + 80#64) 8))) := by
  have h : cellsDown (r + 56#64) 4 =
      (memRegion (r + 56#64) 8 ∗ (memRegion (r + 56#64 + 8#64) 8 ∗
        (memRegion (r + 56#64 + 8#64 + 8#64) 8 ∗
          (memRegion (r + 56#64 + 8#64 + 8#64 + 8#64) 8 ∗ SepProp.emp)))) := rfl
  rw [h, show r + 56#64 + 8#64 = r + 64#64 from by bv_omega,
    show r + 64#64 + 8#64 = r + 72#64 from by bv_omega,
    show r + 72#64 + 8#64 = r + 80#64 from by bv_omega, sepConj_emp]

/-- The read-only CCT record, OPENED at its three words with word 0 split into halves, as the two reads of
`4(%r12)` (call 6's `rcx` and call 10's `rdi`) need it. -/
def CctOpen (cx : BitVec 64) (x : ClassCtor) (w0 w1 w2 : BitVec 64) : SepProp :=
  ((cx ↦₃₂ᵣ BitVec.extractLsb' 0 32 w0) ∗ ((cx + 4#64) ↦₃₂ᵣ BitVec.extractLsb' 32 32 w0)) ∗
    ((cx + 8#64) ↦₆₄ᵣ w1) ∗ ((cx + 16#64) ↦₆₄ᵣ w2) ∗ (w2 ↦₆₄ᵣ* List.map kindWord x.kinds)

theorem cc_end_any {m : Mem 64} {P R X : SepProp} (hm : m ⊨ P) (he : P ⊢ R ∗ X) : m ⊨ anyHeap ∗ R :=
  SepProp.Satisfies.mono (SepProp.entails_trans he (by
    rw [sepConj_comm]; exact sepConj_mono_left (entails_anyHeap _))) hm

/-- **The buffer split at any index.** At or above the length the second piece is `IbList (L + 4 n) []`, which
is `emp`, so the equality holds there too and the address of the empty piece does not matter. That is the
degenerate reading of call 8 and it is true for the right reason: `mk_app_n` is lent nothing, its `HsRO` is
empty, and the model step is `mkAppN mc []` on both sides, so nothing is read beyond the filled buffer. -/
theorem cb_ibList_split' (L : BitVec 64) (hs : List Handle) (n : Nat) :
    IbList L (u32s hs) =
      (IbList L (u32s (hs.take n)) ∗ IbList (L + BitVec.ofNat 64 (4 * n)) (u32s (hs.drop n))) := by
  by_cases hn : n ≤ hs.length
  · have e := X86WP.Heap.WordList.words32_append L (u32s (hs.take n)) (u32s (hs.drop n))
    rw [← List.map_append, List.take_append_drop, List.length_map, List.length_take,
      Nat.min_eq_left hn] at e
    exact e
  · have hge : hs.length ≤ n := by omega
    have hd : hs.drop n = [] := by
      first
        | exact List.drop_eq_nil_of_le hge
        | exact List.drop_eq_nil_iff_le.mpr hge
        | simp [hge]
    have ht : hs.take n = hs := by
      first
        | exact List.take_of_length_le hge
        | exact List.take_all_of_le hge
        | simp [hge]
    rw [hd, ht, show IbList (L + BitVec.ofNat 64 (4 * n)) (u32s ([] : List Handle)) = emp from rfl,
      sepConj_emp]

open ConLecheX86.Prove.F11.G4T.MinorSlot (RdRO RdFits)

/-- **A G without the class record of class `c`**. -/
def cc_groTmajHole (A : BitVec 64) (g : ClassGen) (q : GGhost) (c : Nat) : SepProp :=
  ⌜GOK g q.gw ∧ RdOK A 64 ∧ q.rd.slots = g.slots ∧ RdFits q.rd q.Ps ∧ RdOK (gRD q.gw) 24 ∧
      RdOK q.SA (24 * q.rd.slots.length)⌝ ∗ (A ↦₆₄ᵣ* q.gw) ∗
    HsRO (gParams q.gw) g.params ∗
    (msRO (gMS q.gw) (g.cls.take c) ∗
      msRO (gMS q.gw + BitVec.ofNat 64 (64 * (c + 1))) (g.cls.drop (c + 1))) ∗
    HsRO (gFormers q.gw) g.formerTys ∗ RdRO (gRD q.gw) q.rd g.cls.length q.SA q.RC q.Ps ∗
    CtorsRO (gCtors q.gw) g.ctors ∗ HsRO (gPre q.gw) g.pre

theorem cc_gro_tmaj_split {A : BitVec 64} {g : ClassGen} {q : GGhost} {c : Nat}
    (hc : c < g.cls.length) :
    GRO A g q = (TmajRO (gMS q.gw + BitVec.ofNat 64 (64 * c)) g.cls[c] ∗ cc_groTmajHole A g q c) := by
  unfold GRO GROw cc_groTmajHole
  rw [P2.msRO_at (gMS q.gw) g.cls c hc,
    show gMS q.gw + BitVec.ofNat 64 (64 * c) + 64#64 =
        gMS q.gw + BitVec.ofNat 64 (64 * (c + 1)) from by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega]
  ac_rfl

/-- **An empty argument list owns no bytes.** Out of range the caller hands call 5 the ghost argument list
`[]`, and its `HsRO` stays in the region as an empty conjunct that has no counterpart in `Mem5`. The two side
conditions of `HsRO`'s definition are vacuous for `[]`, so the whole thing is `emp` and the caller drops it. -/
theorem cc_hsRO_nil (a : BitVec 64) : HsRO a ([] : List Handle) = (SepProp.emp : SepProp) := by
  rw [P1.hsRO_eq,
    pure_sepConj_of_true ⟨fun _ h => absurd h List.not_mem_nil, fun j hj => absurd hj (by simp)⟩]
  rfl

/-- **The buffer's padding and the junk above it are ONE region.** `Mem5` keeps the bytes between the spine
buffer's end and the room's top as one region, while the caller has them in two pieces: the rounding the
allocator added above the `4 n` bytes `spine_fill` wrote, and what lies between the allocation's top and the
room's. An equality, so the caller rewrites `Mem5`'s region into its own two and `xent` then cancels. -/
theorem cc_region_join (buf rt5 : BitVec 64) (n m : Nat)
    (hbn : (buf + BitVec.ofNat 64 n).toNat = buf.toNat + n)
    (hbm : (buf + BitVec.ofNat 64 m).toNat = buf.toNat + m)
    (hnm : n ≤ m) (hmt : buf.toNat + m ≤ rt5.toNat) :
    memRegion (buf + BitVec.ofNat 64 n) (rt5.toNat - (buf.toNat + n)) =
      memRegion (buf + BitVec.ofNat 64 n) (m - n) ∗
        memRegion (buf + BitVec.ofNat 64 m) (rt5.toNat - (buf + BitVec.ofNat 64 m).toNat) := by
  have haddr : buf + BitVec.ofNat 64 m = buf + BitVec.ofNat 64 n + BitVec.ofNat 64 (m - n) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hbn hbm ⊢
    omega
  have hlt := rt5.isLt
  rw [hbm, haddr,
    show rt5.toNat - (buf.toNat + n) = (m - n) + (rt5.toNat - (buf.toNat + m)) from by omega,
    memRegion_split (buf + BitVec.ofNat 64 n) (m - n) (rt5.toNat - (buf.toNat + m)) (by omega)]

theorem cct_fold (X : BitVec 64) (x : ClassCtor) (w0 w1 w2 : BitVec 64)
    (hcok : CctOK x [w0, w1, w2]) (hrdX : RdOK X 24)
    (hrdk : RdOK w2 (8 * x.kinds.length)) :
    CctOpen X x w0 w1 w2 ⊢ CctRO X x := by
  rw [cctRO_eq]
  refine Entails.trans ?_ (Entails.sepExists_intro [w0, w1, w2])
  unfold CctOpen
  simp only [CctROw]
  rw [pure_sepConj_of_true ⟨hcok, hrdX, hrdk⟩, pointsToWords64RO_cons, pointsToWords64RO_cons,
    pointsToWords64RO_cons, pointsToWords64RO_nil, sepConj_emp, pointsTo64RO_halves X w0,
    show cctKinds [w0, w1, w2] = w2 from rfl]
  xnormt
  xent

/-- **A frame slot a `movl` wrote, as the `cp1` cut keeps it**: the word in the low four bytes and the high
four any (`slotLo` of the cut table). -/
theorem slot_lo_give (sp v : BitVec 64) (u : BitVec 32) :
    (sp ↦₆₄ putW v 0 Width.W32 u) ⊢ ((sp ↦₃₂ u) ∗ memRegion (sp + 4#64) 4) := by
  rw [X86WP.Heap.pointsTo64_halves,
    show BitVec.extractLsb' 0 32 (putW v 0 Width.W32 u) = u from by
      simpa [BitVec.extractLsb'] using putW_read v (o := 0) (w := Width.W32) u (by decide)]
  exact sepConj_mono (Entails.refl _) (pointsTo32_memRegion _ _)

end ConLecheX86.Prove.F11.G4.Part144.ConclC
