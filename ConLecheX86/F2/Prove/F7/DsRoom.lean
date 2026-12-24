import ConLecheX86.F2.Prove.F7.DefeqStuckCuts
import ConLecheX86.F2.Prove.F7.KSpine
import ConLecheX86.F2.Prove.F5.Spine2
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F5.SpineC2
import ConLecheX86.F2.Prove.F7.DefeqArms
import ConLecheX86.F2.Prove.F7.DefeqIface
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.G7aEtaSpec
import ConLecheX86.F2.Prove.F7.G7eCode
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KEnv
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.LitK
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.EquivC
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.WcallK2
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.Hand.Prove.F7.U79.FillK
import ConLecheX86.Hand.Prove.F7.U79.FillR
import ConLecheX86.F2.Prove.F7.Offset
import ConLecheX86.F2.Prove.F7.DqLastC
import ConLecheX86.F2.Prove.F7.ByteLit.TailAt

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F7.DefeqStuck
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7.DefeqStuck

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)

/-- Every 4-byte list is the little-endian bytes of one 32-bit word. -/
theorem room_bytesW32_surj (bs : List (BitVec 8)) (hl : bs.length = 4) :
    ∃ v : BitVec 32, bytesW .W32 v = bs := by
  refine ⟨BitVec.ofInt 32 (Int.ofBytes (bs.map UInt8.ofBitVec)), ?_⟩
  have hb := Int.toBytes_bmod_ofBytes 4 (bs.map UInt8.ofBitVec) (by simp [hl])
  simp only [bytesW, Width.bytes, Width.bits, BitVec.toInt_ofInt]
  rw [show (2 : Nat) ^ 32 = 256 ^ 4 by decide, hb]
  simp [List.map_map, Function.comp_def]

/-- Four owned bytes are a 32-bit cell of any contents. -/
theorem room_region_four (a : BitVec 64) : memRegion a 4 ⊢ ∃∗ v : BitVec 32, a ↦₃₂ v := by
  rw [memRegion_eq_bytes (by decide)]
  rintro h ⟨bs, hb⟩
  dsimp only at hb
  rw [pure_sepConj] at hb
  obtain ⟨v, hv⟩ := room_bytesW32_surj bs hb.1
  refine ⟨v, ?_⟩
  show (a ↦₃₂ v).holds h
  have e : (a ↦₃₂ v) = (a ↦ₛ bytesW .W32 v) := ptsW_eq .W32 a v
  rw [e, hv]; exact hb.2

/-- A 32-bit cell is four owned bytes. -/
theorem room_pts32_region (a : BitVec 64) (v : BitVec 32) : (a ↦₃₂ v) ⊢ memRegion a 4 := by
  have e : (a ↦₃₂ v) = (a ↦ₛ bytesW .W32 v) := ptsW_eq .W32 a v
  rw [e]
  have := pointsToBytes_memRegion a (bytesW .W32 v)
  rwa [bytesW_length] at this

/-- `4 k` owned bytes are `k` 32-bit cells of any contents. -/
theorem room_region_words32 (a : BitVec 64) (k : Nat) (hk : 4 * k ≤ 2 ^ 64) :
    memRegion a (4 * k) ⊢ ∃∗ ws : List (BitVec 32), ⌜ws.length = k⌝ ∗
      ConLecheX86.Prove.Store.pointsToWords32 a ws := by
  induction k generalizing a with
  | zero =>
    rw [Nat.mul_zero, memRegion_zero]
    exact entails_trans (pure_intro (P := emp) (rfl : ([] : List (BitVec 32)).length = 0))
      (sepExists_intro
        (P := fun ws => ⌜ws.length = 0⌝ ∗ ConLecheX86.Prove.Store.pointsToWords32 a ws) [])
  | succ k ih =>
    rw [show 4 * (k + 1) = 4 + 4 * k by lia, memRegion_split a 4 (4 * k) (by lia)]
    refine entails_trans (sepConj_mono (room_region_four a) (ih (a + BitVec.ofNat 64 4) (by lia))) ?_
    rw [sepExists_sepConj]
    refine sepExists_elim fun v => ?_
    rw [sepConj_sepExists]
    refine sepExists_elim fun ws => ?_
    refine entails_trans ?_ (sepExists_intro
      (P := fun ws => ⌜ws.length = k + 1⌝ ∗ ConLecheX86.Prove.Store.pointsToWords32 a ws) (v :: ws))
    rw [sepConj_left_comm]
    refine pure_elim fun hl => ?_
    refine entails_trans ?_ (pure_intro (by simp [hl]))
    exact entails_refl _

/-- `k` 32-bit cells are `4 k` owned bytes. -/
theorem room_words32_region (a : BitVec 64) (ws : List (BitVec 32)) (hk : 4 * ws.length ≤ 2 ^ 64) :
    ConLecheX86.Prove.Store.pointsToWords32 a ws ⊢ memRegion a (4 * ws.length) := by
  induction ws generalizing a with
  | nil =>
    rw [ConLecheX86.Prove.Store.pointsToWords32_nil, List.length_nil, Nat.mul_zero, memRegion_zero]
    exact entails_refl _
  | cons v ws ih =>
    rw [ConLecheX86.Prove.Store.pointsToWords32_cons, List.length_cons,
      show 4 * (ws.length + 1) = 4 + 4 * ws.length by lia,
      memRegion_split a 4 (4 * ws.length) (by simp at hk; lia)]
    exact sepConj_mono (room_pts32_region a v) (ih (a + 4#64) (by simp at hk; lia))

/-! ## 2. The size of the two buffers: `(8k + 15) & -16` -/

/-- The bytes `defeq_stuck__room` takes off the stack for the two u32 buffers of `k` cells each:
`leaq 15(,%r13,8), %rcx ; andq $-16, %rcx` with `r13 = k`. -/
def roomSize (k : Nat) : Nat := 16 * ((8 * k + 15) / 16)

theorem roomSize_ge (k : Nat) : 8 * k ≤ roomSize k := by unfold roomSize; lia
theorem roomSize_le (k : Nat) : roomSize k ≤ 8 * k + 15 := by unfold roomSize; lia
theorem roomSize_mod (k : Nat) : roomSize k % 16 = 0 := by unfold roomSize; lia

/-- `andq $-16` on the machine is `roomSize` on the index. -/
theorem room_and_m16_toNat (y : BitVec 64) :
    (y &&& 18446744073709551600#64).toNat = 16 * (y.toNat / 16) := by
  rw [BitVec.toNat_and]
  have hm : (18446744073709551600#64).toNat = (2 ^ 60 - 1) <<< 4 := by decide
  rw [hm, ConLecheX86.Prove.Store.and_mask]
  have := y.isLt
  lia

/-! ## 3. The carve: two u32 buffers of `k` cells inside `roomSize k` bytes -/

/-- **A list of `2k` cells at `a` is the first `k` at `a` and the last `k` at `a + 4k`**. Stated with the tail `T` of the assertion, so
that the rewrite needs no re-association at the use site: the flat right-nested form the stepping tactic
meets is `A ∗ B ∗ T`, in which `A ∗ B` is not a subterm. -/
theorem room_split2 (a : BitVec 64) (ws : List (BitVec 32)) (k : Nat) (T : SepProp)
    (hl : ws.length = 2 * k) :
    (ConLecheX86.Prove.Store.pointsToWords32 a ws ∗ T) =
      (ConLecheX86.Prove.Store.pointsToWords32 a (ws.take k) ∗
        ConLecheX86.Prove.Store.pointsToWords32 (a + BitVec.ofNat 64 (4 * k)) (ws.drop k) ∗ T) := by
  have h1 : (ws.take k).length = k := by rw [List.length_take]; lia
  have h2 := ConLecheX86.Prove.Store.pointsToWords32_append a (ws.take k) (ws.drop k)
  rw [List.take_append_drop, h1] at h2
  rw [h2, sepConj_assoc]

/-- The two buffers joined again (`room_split2` read right to left, at the lengths `uncarve` has). -/
theorem room_join2 {k : Nat} (a : BitVec 64) (us vs : List (BitVec 32)) (T : SepProp)
    (hu : us.length = k) :
    (ConLecheX86.Prove.Store.pointsToWords32 a us ∗
        ConLecheX86.Prove.Store.pointsToWords32 (a + BitVec.ofNat 64 (4 * k)) vs ∗ T) =
      (ConLecheX86.Prove.Store.pointsToWords32 a (us ++ vs) ∗ T) := by
  subst hu
  rw [ConLecheX86.Prove.Store.pointsToWords32_append, sepConj_assoc]

theorem room_take_len {ws : List (BitVec 32)} {k : Nat} (hl : ws.length = 2 * k) :
    (ws.take k).length = k := by rw [List.length_take]; lia

theorem room_drop_len {ws : List (BitVec 32)} {k : Nat} (hl : ws.length = 2 * k) :
    (ws.drop k).length = k := by rw [List.length_drop]; lia

/-- **The two buffers carved from the top of the stack area below `r`**: `2k` cells of any contents at
`r - roomSize k`, the pad, and the rest of the area. -/
theorem room_carve {lo r : BitVec 64} {k : Nat} (h : lo.toNat + roomSize k ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) ⊢ ∃∗ ws : List (BitVec 32), ⌜ws.length = 2 * k⌝ ∗
      ConLecheX86.Prove.Store.pointsToWords32 (r - BitVec.ofNat 64 (roomSize k)) ws ∗
        memRegion (r - BitVec.ofNat 64 (roomSize k) + BitVec.ofNat 64 (8 * k)) (roomSize k - 8 * k) ∗
        memRegion lo ((r - BitVec.ofNat 64 (roomSize k)).toNat - lo.toNat) := by
  have hr := r.isLt
  have hc := roomSize_ge k
  rw [memRegion_split_below (n := roomSize k) h]
  have e1 : r.toNat - roomSize k - lo.toNat = (r - BitVec.ofNat 64 (roomSize k)).toNat - lo.toNat := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [e1]
  have e2 := memRegion_split (r - BitVec.ofNat 64 (roomSize k)) (4 * (2 * k)) (roomSize k - 8 * k)
    (by lia)
  rw [show 4 * (2 * k) + (roomSize k - 8 * k) = roomSize k by lia,
    show (BitVec.ofNat 64 (4 * (2 * k))) = BitVec.ofNat 64 (8 * k) by congr 1; lia] at e2
  rw [e2, sepConj_assoc]
  refine entails_trans (sepConj_mono_left (room_region_words32 _ (2 * k) (by lia))) ?_
  rw [sepExists_sepConj]
  refine sepExists_elim fun ws => ?_
  refine entails_trans ?_ (sepExists_intro ws)
  rw [sepConj_assoc]
  exact entails_refl _

/-- **The two buffers given back to the stack area** (after `addq %rcx, %rsp`). -/
theorem room_uncarve {lo r : BitVec 64} {k : Nat} {us vs : List (BitVec 32)}
    (h : lo.toNat + roomSize k ≤ r.toNat) (hu : us.length = k) (hv : vs.length = k) :
    (ConLecheX86.Prove.Store.pointsToWords32 (r - BitVec.ofNat 64 (roomSize k)) us ∗
        ConLecheX86.Prove.Store.pointsToWords32
          (r - BitVec.ofNat 64 (roomSize k) + BitVec.ofNat 64 (4 * k)) vs ∗
        memRegion (r - BitVec.ofNat 64 (roomSize k) + BitVec.ofNat 64 (8 * k)) (roomSize k - 8 * k) ∗
        memRegion lo ((r - BitVec.ofNat 64 (roomSize k)).toNat - lo.toNat)) ⊢
      memRegion lo (r.toNat - lo.toNat) := by
  have hr := r.isLt
  have hc := roomSize_ge k
  rw [room_join2 (k := k) _ us vs _ hu, memRegion_split_below (n := roomSize k) h]
  have e1 : r.toNat - roomSize k - lo.toNat = (r - BitVec.ofNat 64 (roomSize k)).toNat - lo.toNat := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [e1]
  have e2 := memRegion_split (r - BitVec.ofNat 64 (roomSize k)) (4 * (2 * k)) (roomSize k - 8 * k)
    (by lia)
  rw [show 4 * (2 * k) + (roomSize k - 8 * k) = roomSize k by lia,
    show (BitVec.ofNat 64 (4 * (2 * k))) = BitVec.ofNat 64 (8 * k) by congr 1; lia] at e2
  rw [e2, sepConj_assoc]
  refine sepConj_mono_left ?_
  have := room_words32_region (r - BitVec.ofNat 64 (roomSize k)) (us ++ vs) (by
    rw [List.length_append, hu, hv]; lia)
  rwa [List.length_append, hu, hv, show 4 * (k + k) = 4 * (2 * k) by lia] at this

/-- **Carving the two buffers in a WP goal**: the stack area `[lo, r)` becomes two u32 buffers of `k` cells
at `r - c` and `r - c + 4k` (any contents), the pad and the rest of the area. -/
theorem wpS_room_carve {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P F : SepProp} {lo r c : BitVec 64} {k : Nat}
    (h : lo.toNat + roomSize k ≤ r.toNat) (hc : c = BitVec.ofNat 64 (roomSize k))
    (hP : P ⊢ memRegion lo (r.toNat - lo.toNat) ∗ F)
    (hw : ∀ us vs : List (BitVec 32), us.length = k → vs.length = k →
      wpS p Q E s (SepProp.Satisfies ((ConLecheX86.Prove.Store.pointsToWords32 (r - c) us ∗
        ConLecheX86.Prove.Store.pointsToWords32 (r - c + BitVec.ofNat 64 (4 * k)) vs ∗
        memRegion (r - c + BitVec.ofNat 64 (8 * k)) (roomSize k - 8 * k) ∗
        memRegion lo ((r - c).toNat - lo.toNat)) ∗ F))) :
    wpS p Q E s (SepProp.Satisfies P) := by
  intro m hm
  have hm' := SepProp.Satisfies.mono
    (entails_trans hP (sepConj_mono_left (room_carve (k := k) h))) hm
  rw [sepExists_sepConj] at hm'
  obtain ⟨hh, ⟨ws, hws⟩, hk⟩ := hm'
  dsimp only at hws
  rw [sepConj_assoc, pure_sepConj] at hws
  subst hc
  refine hw (ws.take k) (ws.drop k) (room_take_len hws.1) (room_drop_len hws.1) m ⟨hh, ?_, hk⟩
  rw [← room_split2 _ ws k _ hws.1]
  exact hws.2

open ConLecheX86.F2.Prove.F5.Spine (appArgsAccS_app appArgsAccS_other app_kids)

/-- Every argument the spine reader collects is live. -/
theorem room_appArgs_live {st : Store} (hwf : st.WF2) :
    ∀ (h : Handle) (acc : List Handle) {as : List Handle},
      Red.appArgsAccS st h acc = some as → (∀ c ∈ acc, LiveE st c) → ∀ c ∈ as, LiveE st c := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro acc as ha hacc
    cases hv : st.viewE? h with
    | none => rw [Red.appArgsAccS, hv] at ha; cases ha
    | some v =>
      by_cases hav : ∃ f a, v = .app f a
      · obtain ⟨f, a, rfl⟩ := hav
        by_cases hfh : f < h
        · rw [appArgsAccS_app hv hfh] at ha
          refine ih f hfh (a :: acc) ha ?_
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hc
          · exact (app_kids hwf.toWF hv).2.2.2
          · exact hacc c hc
        · rw [Red.appArgsAccS, hv] at ha; simp only [hfh, ite_false] at ha; cases ha
      · have hna : ∀ f a, v ≠ .app f a := fun f a he => hav ⟨f, a, he⟩
        rw [appArgsAccS_other hv hna] at ha
        cases ha
        exact hacc

/-- A live handle survives `BitVec.ofNat 32` and back. -/
theorem room_ofNat32_toNat {st : Store} (hwf : st.WF2) {a : Handle} (hl : LiveE st a) :
    (BitVec.ofNat 32 a).toNat = a := by
  have h32 : (a : Nat) < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hwf hl
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt h32

/-- The code after the first loop in `b7f`, up to the second loop's label. -/
def rest7f : Program := ⸨prog|
  leaq (%rsp,%r13,4), %rbx
  movq %r13, %rdx⸩

/-- The code after the second loop in `b7g`, up to its end: the two buffers' ends into `rbx`, `rbp`, and `-k` into
`r13`. -/
def rest7g : Program := ⸨prog|
  leaq (%rbx,%r13,4), %rbp
  negq %r13⸩

theorem b7f_eq : ConLecheX86.F2.Prove.F7.DefeqStuck.b7f = ConLecheX86.Hand.Prove.F5.InlineLoops.BxSp.fillBlk "defeq_stuck__wm2f0l" ++ rest7f := rfl
theorem b7g_eq : ConLecheX86.F2.Prove.F7.DefeqStuck.b7g = ConLecheX86.Hand.Prove.F5.InlineLoops.BpBx.fillBlk "defeq_stuck__wm2f1l" ++ rest7g := rfl

theorem room_hX7 {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.DefeqStuck.code k) :
    XInfixAt (ConLecheX86.F2.Prove.F7.DefeqStuck.b7 ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b7f ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b7g ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b7h ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b7i ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b7j) (k + (ConLecheX86.F2.Prove.F7.DefeqStuck.b0 ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b1 ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b4 ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b4a ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b5).length + (ConLecheX86.F2.Prove.F7.DefeqStuck.b6o ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b6p ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b6 ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b6a ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b6k ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b6b ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b6m).length) :=
  X86WP.Loop.infix_right_at
    (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left
      (X86WP.infix_append_left (X86WP.infix_append_left hk)))))
    (by simp only [List.length_append, Nat.add_assoc])

/-- **The round-trip**: the buffer `spine_fill` filled reads back as the argument list itself. -/
theorem room_map_roundtrip {st : Store} (hwf : st.WF2) :
    ∀ {as : List Handle}, (∀ c ∈ as, LiveE st c) →
      (as.map (BitVec.ofNat 32)).map BitVec.toNat = as := by
  intro as
  induction as with
  | nil => intro _; rfl
  | cons a as ih =>
    intro hlive
    rw [List.map_cons, List.map_cons, room_ofNat32_toNat hwf (hlive a (by simp)),
      ih (fun c hc => hlive c (by simp [hc]))]

/-- Every cell of the filled buffer names a live handle (the comparison's cut facts). -/
theorem room_map_live {st : Store} (hwf : st.WF2) {as : List Handle}
    (hlive : ∀ c ∈ as, LiveE st c) :
    ∀ c ∈ as.map (BitVec.ofNat 32), LiveE st c.toNat := by
  intro c hc
  rw [List.mem_map] at hc
  obtain ⟨a, ha, rfl⟩ := hc
  rw [room_ofNat32_toNat hwf (hlive a ha)]
  exact hlive a ha

/-! ## 5. The give-ups and the block -/

theorem room_end_any {m : DataMem} {P Rc X : SepProp} (hm : m ⊨ P) (he : P ⊢ Rc ∗ X) :
    m ⊨ anyHeap ∗ Rc :=
  SepProp.Satisfies.mono (SepProp.entails_trans he (by
    rw [sepConj_comm]; exact sepConj_mono_left (entails_anyHeap _))) hm

omit [XHost] in
/-- Eight owned bytes are a 64-bit cell of any contents. -/
theorem room_memRegion_eight (a : BitVec 64) : memRegion a 8 ⊢ ∃∗ v : BitVec 64, a ↦₆₄ v := by
  rw [memRegion_eq_bytes (by decide)]
  rintro h ⟨bs, hb⟩
  dsimp only at hb
  rw [pure_sepConj] at hb
  obtain ⟨v, hv⟩ : ∃ v : BitVec 64, bytesW .W64 v = bs := by
    refine ⟨BitVec.ofInt 64 (Int.ofBytes (bs.map UInt8.ofBitVec)), ?_⟩
    have hbb := Int.toBytes_bmod_ofBytes 8 (bs.map UInt8.ofBitVec) (by simp [hb.1])
    simp only [bytesW, Width.bytes, Width.bits, BitVec.toInt_ofInt]
    rw [show (2 : Nat) ^ 64 = 256 ^ 8 by decide, hbb]
    simp [List.map_map, Function.comp_def]
  refine ⟨v, ?_⟩
  show (a ↦₆₄ v).holds h
  have e : (a ↦₆₄ v) = (a ↦ₛ bytesW .W64 v) := ptsW_eq .W64 a v
  rw [e, hv]; exact hb.2

/-- Two 32-bit cells side by side are a 64-bit cell (of some contents). -/
theorem room_cells32_join (a : BitVec 64) (u v : BitVec 32) (T : SepProp) :
    ((a ↦₃₂ u) ∗ ((a + 4#64) ↦₃₂ v) ∗ T) ⊢ (∃∗ w : BitVec 64, a ↦₆₄ w) ∗ T := by
  rw [← sepConj_assoc]
  refine sepConj_mono_left ?_
  have h8 := room_memRegion_eight a
  rw [show (8 : Nat) = 4 + 4 from rfl, memRegion_split a 4 4 (by decide)] at h8
  exact entails_trans (sepConj_mono (room_pts32_region a u) (room_pts32_region _ v)) h8

def DsMemAB (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) (sp : BitVec 64)
    (xi : KImg V) (φ : Nat) : SepProp :=
  (sp ↦₃₂ BitVec.ofNat 32 x.a.a) ∗ ((sp + 4#64) ↦₃₂ BitVec.ofNat 32 x.a.b) ∗
    ((sp + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗ ((sp + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((sp + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((sp + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
    (KCells V x.S x.B xi ∗ KnotWords x.S x.lim φ x.e ∗
      memRegion x.lo (sp.toNat - x.lo.toNat)) ∗ R

/-- The memory of the comparison with the slot at `r0`: the frame below `sp`, the reduction state at `y` and `φ`,
the stack area below the room at `p`, the two buffers and the pad. -/
def DlMemS (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) (sp p : BitVec 64)
    (A B : List (BitVec 32)) (y : KImg V) (φ : Nat) (r0 : BitVec 64) : SepProp :=
  (r0 ↦₃₂ BitVec.ofNat 32 x.a.a) ∗ ((r0 + 4#64) ↦₃₂ BitVec.ofNat 32 x.a.b) ∗
    ((sp + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗ ((sp + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((sp + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((sp + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
    (KCells V x.S x.B y ∗ KnotWords x.S x.lim φ x.e ∗ memRegion x.lo (p.toNat - x.lo.toNat)) ∗
    ConLecheX86.Prove.Store.pointsToWords32 p A ∗
    ConLecheX86.Prove.Store.pointsToWords32 (p + BitVec.ofNat 64 (4 * A.length)) B ∗
    memRegion (p + BitVec.ofNat 64 (8 * A.length)) (roomSize A.length - 8 * A.length) ∗ R

/-- The memory at the comparison's cuts (the slot at `sp`). -/
def DlMem (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) (sp p : BitVec 64)
    (A B : List (BitVec 32)) (y : KImg V) (φ : Nat) : SepProp :=
  DlMemS V x R ra t sp p A B y φ sp

/-- `DlMemS` with the two buffers split around the pair `i`, its two cells at `ea` and `eb`. -/
def DlMemX (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) (sp p : BitVec 64)
    (A B : List (BitVec 32)) (y : KImg V) (φ : Nat) (r0 ea eb : BitVec 64) (i : Nat) : SepProp :=
  (r0 ↦₃₂ BitVec.ofNat 32 x.a.a) ∗ ((r0 + 4#64) ↦₃₂ BitVec.ofNat 32 x.a.b) ∗
    ((sp + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗ ((sp + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((sp + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((sp + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
    (KCells V x.S x.B y ∗ KnotWords x.S x.lim φ x.e ∗ memRegion x.lo (p.toNat - x.lo.toNat)) ∗
    ConLecheX86.Prove.Store.pointsToWords32 p (A.take i) ∗ (ea ↦₃₂ A.getD i 0#32) ∗
    ConLecheX86.Prove.Store.pointsToWords32 (ea + 4#64) (A.drop (i + 1)) ∗
    ConLecheX86.Prove.Store.pointsToWords32 (p + BitVec.ofNat 64 (4 * A.length)) (B.take i) ∗
    (eb ↦₃₂ B.getD i 0#32) ∗ ConLecheX86.Prove.Store.pointsToWords32 (eb + 4#64) (B.drop (i + 1)) ∗
    memRegion (p + BitVec.ofNat 64 (8 * A.length)) (roomSize A.length - 8 * A.length) ∗ R

/-- What `defeq` does not touch at a call inside the comparison (`DlMemX` without the reduction state and the stack
area below `p`). -/
def DlFrame (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) (sp p : BitVec 64)
    (A B : List (BitVec 32)) (r0 ea eb : BitVec 64) (i : Nat) : SepProp :=
  (r0 ↦₃₂ BitVec.ofNat 32 x.a.a) ∗ ((r0 + 4#64) ↦₃₂ BitVec.ofNat 32 x.a.b) ∗
    ((sp + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗ ((sp + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((sp + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((sp + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
    ConLecheX86.Prove.Store.pointsToWords32 p (A.take i) ∗ (ea ↦₃₂ A.getD i 0#32) ∗
    ConLecheX86.Prove.Store.pointsToWords32 (ea + 4#64) (A.drop (i + 1)) ∗
    ConLecheX86.Prove.Store.pointsToWords32 (p + BitVec.ofNat 64 (4 * A.length)) (B.take i) ∗
    (eb ↦₃₂ B.getD i 0#32) ∗ ConLecheX86.Prove.Store.pointsToWords32 (eb + 4#64) (B.drop (i + 1)) ∗
    memRegion (p + BitVec.ofNat 64 (8 * A.length)) (roomSize A.length - 8 * A.length) ∗ R

omit [XHost] in
/-- A list of 32-bit cells split around its cell `i`. -/
theorem dl_cell (a : BitVec 64) (l : List (BitVec 32)) {i : Nat} (hi : i < l.length) :
    ConLecheX86.Prove.Store.pointsToWords32 a l =
      (ConLecheX86.Prove.Store.pointsToWords32 a (l.take i) ∗
        ((a + BitVec.ofNat 64 (4 * i)) ↦₃₂ l.getD i 0#32) ∗
        ConLecheX86.Prove.Store.pointsToWords32 (a + BitVec.ofNat 64 (4 * i) + 4#64) (l.drop (i + 1))) := by
  rw [ConLecheX86.F2.Prove.F7.Offset.p32_split a l (Nat.le_of_lt hi),
    ConLecheX86.F2.Prove.F7.Offset.p32_drop _ l hi,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

omit [XHost] in
theorem dlMem_eq_S {x : KArgs V HHD} {R : SepProp} {ra : Int64} {t : MachineData} {sp p : BitVec 64}
    {A B : List (BitVec 32)} {y : KImg V} {φ : Nat} {r0 : BitVec 64} (hr0 : r0 = sp) :
    DlMem V x R ra t sp p A B y φ = DlMemS V x R ra t sp p A B y φ r0 := by
  subst hr0; rfl

omit [XHost] in
theorem dlMemS_eq_X {x : KArgs V HHD} {R : SepProp} {ra : Int64} {t : MachineData} {sp p : BitVec 64}
    {A B : List (BitVec 32)} {y : KImg V} {φ : Nat} {r0 ea eb : BitVec 64} {i : Nat}
    (hi : i < A.length) (hib : i < B.length) (hea : p + BitVec.ofNat 64 (4 * i) = ea)
    (heb : p + BitVec.ofNat 64 (4 * A.length) + BitVec.ofNat 64 (4 * i) = eb) :
    DlMemS V x R ra t sp p A B y φ r0 = DlMemX V x R ra t sp p A B y φ r0 ea eb i := by
  subst hea heb
  simp only [DlMemS, DlMemX]
  rw [dl_cell p A hi, dl_cell _ B hib]
  simp only [sepConj_assoc]

/-- **The room given back at an exit**: the two buffers, the pad and the stack area below them are the stack area
below `sp` again, and the slot is an 8-byte cell again. -/
theorem dl_back_sat {x : KArgs V HHD} {R : SepProp} {ra : Int64} {t : MachineData} {sp p : BitVec 64}
    {A B : List (BitVec 32)} {y : KImg V} {φ : Nat} {r0 : BitVec 64}
    (hp : p = sp - BitVec.ofNat 64 (roomSize A.length)) (hroom : x.lo.toNat + roomSize A.length ≤ sp.toNat)
    (hbl : B.length = A.length) (hr0 : r0 = sp) {m : DataMem}
    (hm : SepProp.Satisfies (DlMemS V x R ra t sp p A B y φ r0) m) :
    ∃ w, SepProp.Satisfies (DsMem V x R ra t r0 y φ w) m := by
  subst hr0 hp
  have hu := room_uncarve (lo := x.lo) (r := r0) (k := A.length) (us := A) (vs := B) hroom rfl hbl
  have he : DlMemS V x R ra t r0 (r0 - BitVec.ofNat 64 (roomSize A.length)) A B y φ r0 ⊢
      ∃∗ w : BitVec 64, DsMem V x R ra t r0 y φ w := by
    simp only [DlMemS, DsMem]
    refine entails_trans (room_cells32_join r0 _ _ _) ?_
    rw [sepExists_sepConj]
    refine sepExists_elim fun w => entails_trans ?_ (sepExists_intro w)
    refine entails_trans ?_ (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
      (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (sepConj_mono_right
        (sepConj_mono_right hu)))))))))
    xent
  obtain ⟨hh, ⟨w, hw⟩, hkm⟩ := SepProp.Satisfies.mono he hm
  exact ⟨w, hh, hw, hkm⟩

/-- **The address an exit puts back into `rsp`**: `(2 (rbp - rbx) + 15) & -16` added to `rsp = p` is `sp`. -/
theorem dl_back_eq {sp p bx bp r : BitVec 64} {kk : Nat} (hp : p = sp - BitVec.ofNat 64 (roomSize kk))
    (hbx : bx = p + BitVec.ofNat 64 (4 * kk)) (hbp : bp = p + BitVec.ofNat 64 (8 * kk)) (hr : r = p)
    (hkb : 8 * kk + 15 < 2 ^ 64) (hroom : roomSize kk ≤ sp.toNat) :
    ((bp - bx) * 2#64 + 15#64 &&& 18446744073709551600#64) + r = sp := by
  have hpl := p.isLt
  have hspl := sp.isLt
  have hpN : p.toNat = sp.toNat - roomSize kk := by
    rw [hp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    have := roomSize_le kk; lia
  have hc : ((bp - bx) * 2#64 + 15#64 &&& 18446744073709551600#64) = BitVec.ofNat 64 (roomSize kk) := by
    apply BitVec.eq_of_toNat_eq
    rw [room_and_m16_toNat, BitVec.toNat_ofNat]
    subst hbx hbp
    have hle := roomSize_ge kk
    have hle2 := roomSize_le kk
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_sub, BitVec.toNat_ofNat]
    unfold roomSize at hle hle2 ⊢
    lia
  rw [hc, hr]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hpN]
  have := roomSize_le kk
  lia

/-- An exit from a region of an inner table to a cut of the function's table. -/
theorem dl_exit_outer {ι ι' : Type} {C : Cuts ι} {C' : Cuts ι'} {post : MachineState → Prop} {n n' : Nat}
    (j : ι) {l : String} (hl : C.lab j = l) {s : MachineData} {M : DataMem → Prop}
    (h : ∀ m, M m → C.pre j { s with dmem := m } ∧ C.mem j { s with dmem := m } m ∧
      C.meas j { s with dmem := m } < n) :
    ExitS (fun a s' => Runs a s' (C'.Tgt (C.Tgt post n) n')) (Kraken.Labels.label! l) s M := by
  intro m hm
  obtain ⟨h1, h2, h3⟩ := h m hm
  exact Runs.done (Or.inl (Or.inr ⟨j, by simp only [Cuts.addr, hl], ⟨h1, h2⟩, h3⟩))

omit [XHost] in
theorem dl_zx32 {v : Nat} (hv : v < 2 ^ 32) : (BitVec.setWidth 64 (BitVec.ofNat 32 v)).toNat = v := by
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; lia

omit [XHost] in
theorem dl_getD_mem {l : List (BitVec 32)} {i : Nat} (hi : i < l.length) : l.getD i 0#32 ∈ l := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi

/-- The cuts of the comparison: the loop's head at the pair `i`, and the step to the next pair. -/
inductive DlCut (V : KView) where
  | loop (i : Nat) (σ : RState) (y : KImg V) (φ : Nat)
  | next (i : Nat) (σ : RState) (y : KImg V) (φ : Nat)
  | last (i : Nat) (σ : RState) (y : KImg V) (φ : Nat)

/-- The model's run of the pairs from `i` on, at the state `σ`, leads to the two tails. -/
def DlGoal (n : Nat) (x : KArgs V HHD) (A B : List (BitVec 32)) (i : Nat) (σ : RState) : Prop :=
  (∀ σ', defEqListH x.fe x.e (K x.fe n x.e) x.a.d ((A.drop i).map BitVec.toNat)
      ((B.drop i).map BitVec.toNat) σ = .ok (true, σ') → TrueTail V K n x σ') ∧
    (∀ σ', defEqListH x.fe x.e (K x.fe n x.e) x.a.d ((A.drop i).map BitVec.toNat)
      ((B.drop i).map BitVec.toNat) σ = .ok (false, σ') → StuckTail V K n x σ')

/-- The registers at the comparison's cuts at the pair `i` (`kk` pairs). -/
def DlRegs (x : KArgs V HHD) (t : MachineData) (p : BitVec 64) (kk i : Nat) (s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = p ∧ s.regs.rbx.toBitVec = p + BitVec.ofNat 64 (4 * kk) ∧
    s.regs.rbp.toBitVec = p + BitVec.ofNat 64 (8 * kk) ∧
    s.regs.r13.toBitVec = BitVec.ofNat 64 i - BitVec.ofNat 64 kk ∧
    s.regs.r12.toBitVec.toNat = x.a.d ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
    s.df = false ∧ Kept t s

/-- What holds of the room through the comparison. -/
def DlFix (x : KArgs V HHD) (t : MachineData) (sp p : BitVec 64) (A B : List (BitVec 32)) : Prop :=
  sp = t.regs.rsp.toBitVec - 40#64 ∧ p = sp - BitVec.ofNat 64 (roomSize A.length) ∧ sp.toNat % 16 = 0 ∧
    x.lo.toNat + cStackSlack + roomSize A.length ≤ sp.toNat ∧ B.length = A.length ∧ 1 ≤ A.length ∧
    8 * A.length + 15 < 2 ^ 64 ∧ StackArea x.lo (p - 8#64) ∧ RdOK sp 48 ∧ RdOK p (4 * A.length) ∧
    RdOK (p + BitVec.ofNat 64 (4 * A.length)) (4 * A.length)

/-- **The cut table of the comparison**, inside `defeq_stuck`'s at rank `n`, entry ghost `x`, caller frame `R`,
return address `ra`, entry state `t`; `sp` the frame's `rsp`, `p` the room's, `A` and `B` the two buffers. -/
def dlcuts (n : Nat) (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) (sp p : BitVec 64)
    (A B : List (BitVec 32)) : Cuts (DlCut V) where
  lab
    | .loop .. => "defeq_stuck__dl_loop"
    | .next .. => "defeq_stuck__dl_next"
    | .last .. => "defeq_stuck__open"
  pre
    | .loop i σ y φ => fun s => DlRegs V x t p A.length i s ∧ i < A.length ∧ DsState V K n x t σ y φ ∧
        (∀ c ∈ A, LiveE σ.store c.toNat) ∧ (∀ c ∈ B, LiveE σ.store c.toNat) ∧ DlGoal V K n x A B i σ
    | .next i σ y φ => fun s => DlRegs V x t p A.length i s ∧ i < A.length ∧ DsState V K n x t σ y φ ∧
        (∀ c ∈ A, LiveE σ.store c.toNat) ∧ (∀ c ∈ B, LiveE σ.store c.toNat) ∧ DlGoal V K n x A B (i + 1) σ
    | .last i σ y φ => fun s => DlRegs V x t p A.length i s ∧ i + 1 = A.length ∧ DsState V K n x t σ y φ ∧
        (∀ c ∈ A, LiveE σ.store c.toNat) ∧ (∀ c ∈ B, LiveE σ.store c.toNat) ∧ DlGoal V K n x A B i σ ∧ (A.getD i 0#32).toNat ≠ (B.getD i 0#32).toNat ∧
        s.regs.rdi.toBitVec.toNat = (A.getD i 0#32).toNat ∧ s.regs.rsi.toBitVec.toNat = (B.getD i 0#32).toNat ∧ s.regs.rdx.toBitVec.toNat = x.a.d
  mem
    | .loop _ _ y φ | .next _ _ y φ | .last _ _ y φ => fun _ => SepProp.Satisfies (DlMem V x R ra t sp p A B y φ)
  meas
    | .loop i .. => fun _ => 2 * (A.length - i) + 1
    | .next i .. => fun _ => 2 * (A.length - i)
    | .last .. => fun _ => 0

theorem dlGoal_true {n : Nat} {x : KArgs V HHD} {A B : List (BitVec 32)} {i : Nat} {σ σ' : RState}
    (hi : i < A.length) (hib : i < B.length)
    (hq : (K x.fe n x.e).defeq x.a.d (A.getD i 0#32).toNat (B.getD i 0#32).toNat σ = .ok (true, σ'))
    (h : DlGoal V K n x A B i σ) : DlGoal V K n x A B (i + 1) σ' := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hib, Option.getD_some] at hq
  have e := ConLecheX86.F2.Prove.F7.Offset.dl_step (fe := x.fe) (e := x.e) hi hib hq
  exact ⟨fun σ'' h' => h.1 σ'' (e.trans h'), fun σ'' h' => h.2 σ'' (e.trans h')⟩

theorem dlGoal_false {n : Nat} {x : KArgs V HHD} {A B : List (BitVec 32)} {i : Nat} {σ σ' : RState}
    (hi : i < A.length) (hib : i < B.length)
    (hq : (K x.fe n x.e).defeq x.a.d (A.getD i 0#32).toNat (B.getD i 0#32).toNat σ = .ok (false, σ'))
    (h : DlGoal V K n x A B i σ) : StuckTail V K n x σ' := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hib, Option.getD_some] at hq
  have e := ConLecheX86.F2.Prove.F7.Offset.dl_step (fe := x.fe) (e := x.e) hi hib hq
  exact h.2 σ' e

theorem dlGoal_end {n : Nat} {x : KArgs V HHD} {A B : List (BitVec 32)} {i : Nat} {σ : RState}
    (hia : A.length ≤ i) (hib : B.length ≤ i) (h : DlGoal V K n x A B i σ) : TrueTail V K n x σ :=
  h.1 σ (ConLecheX86.F2.Prove.F7.Offset.dl_end hia hib)

theorem dlGoal_last {n : Nat} {x : KArgs V HHD} {A B : List (BitVec 32)} {i : Nat} {σ σ' : RState} {v : Bool}
    (hi : i + 1 = A.length) (hbl : B.length = A.length) (h : DlGoal V K n x A B i σ)
    (hr : DqLast.lastH x.e (K x.fe n x.e) x.fe ⟨(A.getD i 0#32).toNat, (B.getD i 0#32).toNat, x.a.d, x.a.a, x.a.b⟩ σ = .ok (v, σ')) :
    MRun V K n x x.σ = .ok (v, σ') := by
  unfold DqLast.lastH at hr
  obtain ⟨q, σ1, hq, hr⟩ : ∃ q σ1, (K x.fe n x.e).defeq x.a.d (A.getD i 0#32).toNat (B.getD i 0#32).toNat σ = .ok (q, σ1) ∧
      (fun q : Bool => (if q then pure true else M3c.stuckIrrelHF2 x.e (K x.fe n x.e) x.fe x.a.d x.a.a x.a.b : RM Bool)) q σ1 = .ok (v, σ') := by
    generalize (fun q : Bool => (if q then pure true else M3c.stuckIrrelHF2 x.e (K x.fe n x.e) x.fe x.a.d x.a.a x.a.b : RM Bool)) = f at hr ⊢
    have e : ((K x.fe n x.e).defeq x.a.d (A.getD i 0#32).toNat (B.getD i 0#32).toNat >>= f) σ =
        (do let p ← (K x.fe n x.e).defeq x.a.d (A.getD i 0#32).toNat (B.getD i 0#32).toNat σ; f p.1 p.2 : Except Stop (Bool × RState)) := rfl
    rw [e] at hr
    cases hq : (K x.fe n x.e).defeq x.a.d (A.getD i 0#32).toNat (B.getD i 0#32).toNat σ with
    | error e => rw [hq] at hr; cases hr
    | ok r => rw [hq] at hr; exact ⟨r.1, r.2, rfl, hr⟩
  cases q with
  | true =>
    cases hr
    exact dlGoal_end V K (Nat.le_of_eq hi.symm) (by lia) (dlGoal_true V K (by lia) (by lia) hq h)
  | false => exact dlGoal_false V K (by lia) (by lia) hq h v σ' hr

omit [XHost] in
theorem slot_join (r : BitVec 64) {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    ((r ↦₃₂ BitVec.ofNat 32 a) ∗ ((r + 4#64) ↦₃₂ BitVec.ofNat 32 b) : SepProp) = (r ↦₆₄ ConLecheX86.Prove.Kept.PairImg.key a b) := by
  rw [X86WP.Heap.pointsTo64_halves]
  have e : (ConLecheX86.Prove.Kept.PairImg.key a b).toNat = a + 2 ^ 32 * b := by
    unfold ConLecheX86.Prove.Kept.PairImg.key; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by lia)
  have e1 : (ConLecheX86.Prove.Kept.PairImg.key a b).extractLsb' 0 32 = BitVec.ofNat 32 a := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.extractLsb'_toNat, e, Nat.shiftRight_zero, BitVec.toNat_ofNat]; lia
  have e2 : (ConLecheX86.Prove.Kept.PairImg.key a b).extractLsb' 32 32 = BitVec.ofNat 32 b := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.extractLsb'_toNat, e, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]; lia
  rw [e1, e2]

omit [XHost] in
theorem ds_back {x : KArgs V HHD} {R : SepProp} {ra : Int64} {t : MachineData} {sp : BitVec 64} {xi : KImg V} {φ : Nat} {w0 : BitVec 64}
    (hsp : sp = t.regs.rsp.toBitVec - 40#64) (hlo : x.lo.toNat + 40 ≤ t.regs.rsp.toBitVec.toNat) {m : DataMem} (hm : m ⊨ DsMem V x R ra t sp xi φ w0) :
    m ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((KCells V x.S x.B xi ∗ KnotWords x.S x.lim φ x.e ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R) := by
  rw [frame5 hlo]
  have hm' := Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
      (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_left (pointsTo64_memRegion _ _)))))) hm
  rw [hsp] at hm'
  rw [show t.regs.rsp.toBitVec - 40#64 + 8#64 = t.regs.rsp.toBitVec - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show t.regs.rsp.toBitVec - 40#64 + 16#64 = t.regs.rsp.toBitVec - 24#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show t.regs.rsp.toBitVec - 40#64 + 24#64 = t.regs.rsp.toBitVec - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show t.regs.rsp.toBitVec - 40#64 + 32#64 = t.regs.rsp.toBitVec - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at hm'
  xsep hm'

/-- Where the comparison's blocks sit. -/
theorem dl_place {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.DefeqStuck.code k) :
    (∃ j, XInfixAt ConLecheX86.F2.Prove.F7.DefeqStuck.b7h j ∧
      XInfixAt ConLecheX86.F2.Prove.F7.DefeqStuck.b7i (j + ConLecheX86.F2.Prove.F7.DefeqStuck.b7h.length)) ∧
      (∃ j, XInfixAt ConLecheX86.F2.Prove.F7.DefeqStuck.b7i j) := by
  have hX := room_hX7 hk
  have h1 := X86WP.Loop.infix_right_at (X86WP.infix_append_left (X86WP.infix_append_left hX)) rfl
  exact ⟨⟨_, h1, X86WP.Loop.infix_right_at (X86WP.infix_append_left hX)
      (by simp only [List.length_append]; lia)⟩,
    ⟨_, X86WP.Loop.infix_right_at (X86WP.infix_append_left hX) rfl⟩⟩

set_option maxHeartbeats 4000000 in
theorem dl_r_next {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.DefeqStuck.code k) (n : Nat)
    (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) (sp p : BitVec 64)
    (A B : List (BitVec 32)) (hfix : DlFix V x t sp p A B) (i : Nat) (σ : RState) (y : KImg V) (φ : Nat) :
    (dlcuts V K n x R ra t sp p A B).Region
      ((cuts V K n x R ra t).Tgt ((armC V K M3c.defeqStuckHF2 n).Outcome 0 x R ra t) 20) (.next i σ y φ) := by
  obtain ⟨hspt, hp, hal, hslk, hbl, hk1, hkb, harea, hsr, hRA, hRB⟩ := hfix
  obtain ⟨-, ⟨j, hb7i⟩⟩ := dl_place hk
  intro s hpre m hmem
  obtain ⟨⟨hsp, hbx, hbp, h13, hr12, h14, h15, hdf, hkept⟩, hi, hst, hlA, hlB, hG⟩ := hpre
  obtain ⟨hS, hB, ⟨-, -, -, hla, hlb⟩, hrep0, -, -, -, -⟩ := hst.1
  have ha32 : x.a.a < 2 ^ 32 := hla.lt32 hrep0.1.wf
  have hb32 : x.a.b < 2 ^ 32 := hlb.lt32 hrep0.1.wf
  have hroomlo : x.lo.toNat + roomSize A.length ≤ sp.toNat := by unfold cStackSlack at hslk; lia
  have hR0 : ((s.regs.rbp.toBitVec - s.regs.rbx.toBitVec) * 2#64 + 15#64 &&& 18446744073709551600#64) +
      s.regs.rsp.toBitVec = sp := dl_back_eq hp hbx hbp hsp hkb (by lia)
  have hrd0 : RdOK (((s.regs.rbp.toBitVec - s.regs.rbx.toBitVec) * 2#64 + 15#64 &&& 18446744073709551600#64) +
      s.regs.rsp.toBitVec) 4 := by rw [hR0]; simpa using hsr.sub 0 4 (by lia)
  have hrd4 : RdOK (((s.regs.rbp.toBitVec - s.regs.rbx.toBitVec) * 2#64 + 15#64 &&& 18446744073709551600#64) +
      s.regs.rsp.toBitVec + 4#64) 4 := by rw [hR0]; exact hsr.sub 4 4 (by lia)
  have hm : SepProp.Satisfies (DlMemS V x R ra t sp p A B y φ
      (((s.regs.rbp.toBitVec - s.regs.rbx.toBitVec) * 2#64 + 15#64 &&& 18446744073709551600#64) +
        s.regs.rsp.toBitVec)) m := by
    rw [hR0]; exact hmem
  simp only [DlMemS] at hm
  refine X86WP.Loop.region_enter_at (b := ConLecheX86.F2.Prove.F7.DefeqStuck.b7i) (l := "defeq_stuck__dl_next")
    (M := SepProp.Satisfies _) hb7i (X86WP.Loop.label_head hb7i rfl) (X86WP.Loop.fall_key _ _) hm ?_
  xrun hk stops (cuts V K n x R ra t)
  case ht =>
    have hne : (s.regs.r13.toBitVec + 1#64 == 0#64) = false := by assumption
    have hne' : s.regs.r13.toBitVec + 1#64 ≠ 0#64 := by simpa using hne
    have hi1 : i + 1 < A.length := by
      refine Nat.lt_of_le_of_ne (by lia) fun hc => hne' ?_
      rw [h13]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
      lia
    xcut (.loop (i + 1) σ y φ)
    case pre =>
      refine ⟨⟨hsp, hbx, hbp, ?_, hr12, h14, h15, hdf, hkept⟩, hi1, hst, hlA, hlB, hG⟩
      show s.regs.r13.toBitVec + 1#64 = BitVec.ofNat 64 (i + 1) - BitVec.ofNat 64 A.length
      rw [h13]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
      lia
    case mem =>
      rw [hR0] at hm
      exact hm
    case meas => first | lia | (simp only [dlcuts]; lia) | (dsimp only [dlcuts]; lia)
  have h0 : s.regs.r13.toBitVec + 1#64 = 0#64 := by assumption
  have hik : i + 1 = A.length := by
    have e := congrArg BitVec.toNat h0
    rw [h13] at e
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat] at e
    lia
  refine dl_exit_outer (C := cuts V K n x R ra t) (Cut.tr σ y φ) rfl fun m3 hm3 => ⟨?_, ?_, ?_⟩
  · refine ⟨⟨hR0.trans hspt, dl_zx32 ha32, dl_zx32 hb32, hr12, h14, h15, hdf, hkept, ?_⟩, hst,
      dlGoal_end V K (by lia) (by lia) hG⟩
    show (((s.regs.rbp.toBitVec - s.regs.rbx.toBitVec) * 2#64 + 15#64 &&& 18446744073709551600#64) +
      s.regs.rsp.toBitVec).toNat % 16 = 0
    rw [hR0]; exact hal
  · exact dl_back_sat V hp hroomlo hbl hR0 hm3
  · exact (by decide : (5 : Nat) < 20)

set_option maxHeartbeats 4000000 in
theorem dl_r_last {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.DefeqStuck.code k) (n : Nat)
    (hlast : (DqLast.lastC V K n).Meets 0 (Kraken.Labels.label! "dq_last"))
    (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) (sp p : BitVec 64)
    (A B : List (BitVec 32)) (hfix : DlFix V x t sp p A B) (i : Nat) (σ : RState) (y : KImg V) (φ : Nat) :
    (dlcuts V K n x R ra t sp p A B).Region
      ((cuts V K n x R ra t).Tgt ((armC V K M3c.defeqStuckHF2 n).Outcome 0 x R ra t) 20) (.last i σ y φ) := by
  obtain ⟨hspt, hp, hal, hslk, hbl, hk1, hkb, -, hsr, -, -⟩ := hfix
  have hb : ∃ j, XInfixAt ConLecheX86.F2.Prove.F7.DefeqStuck.b10o j := ⟨_, (X86WP.infix_append_left (X86WP.infix_append_left hk)).append_right.append_right⟩
  obtain ⟨j, hb⟩ := hb
  intro s hpre m hmem
  obtain ⟨⟨hsp, hbx, hbp, h13, hr12, h14, h15, hdf, hkept⟩, hi, hst, hlA, hlB, hG, hne, hdi, hsi, hdx⟩ := hpre
  obtain ⟨hS, hB, ⟨-, -, -, hla, hlb⟩, hrep0, hφn, hφt, hlim, -⟩ := hst.1
  obtain ⟨hacc0, -, harea0⟩ := hst.2.1
  have hrep : KRep V x.fe y σ := hst.2.2.1
  have hgeo : KGeom V x.x y := hst.2.2.2.1
  have hext : x.σ.store.Ext σ.store := hst.2.2.2.2.1
  have hφ : φ ≤ x.φ := hst.2.2.2.2.2.1
  have hpk := hst.2.2.2.2.2.2.1
  have ha32 : x.a.a < 2 ^ 32 := hla.lt32 hrep0.1.wf
  have hb32 : x.a.b < 2 ^ 32 := hlb.lt32 hrep0.1.wf
  have hroomlo : x.lo.toNat + roomSize A.length ≤ sp.toNat := by unfold cStackSlack at hslk; lia
  have hspN : sp.toNat = t.regs.rsp.toBitVec.toNat - 40 := by
    have h := hst.2.2.2.2.2.2.2
    rw [hspt]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; unfold cStackSlack at h; lia
  have hlo40 : x.lo.toNat + 40 ≤ t.regs.rsp.toBitVec.toNat := by
    have h := hst.2.2.2.2.2.2.2
    unfold cStackSlack at h; lia
  obtain ⟨r0, hr0⟩ : ∃ r0, ((s.regs.rbp.toBitVec - s.regs.rbx.toBitVec) * 2#64 + 15#64 &&& 18446744073709551600#64) + s.regs.rsp.toBitVec = r0 := ⟨_, rfl⟩
  have hR0 : r0 = sp := hr0.symm.trans (dl_back_eq hp hbx hbp hsp hkb (by lia))
  have hrd : RdOK r0 48 := by rw [hR0]; exact hsr
  have hm : SepProp.Satisfies ((r0 ↦₆₄ ConLecheX86.Prove.Kept.PairImg.key x.a.a x.a.b) ∗
      ((r0 + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗ ((r0 + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
      ((r0 + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((r0 + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
      (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      (KCells V x.S x.B y ∗ KnotWords x.S x.lim φ x.e ∗ memRegion x.lo (p.toNat - x.lo.toNat)) ∗
      ConLecheX86.Prove.Store.pointsToWords32 p A ∗
      ConLecheX86.Prove.Store.pointsToWords32 (p + BitVec.ofNat 64 (4 * A.length)) B ∗
      memRegion (p + BitVec.ofNat 64 (8 * A.length)) (roomSize A.length - 8 * A.length) ∗ R) m := by
    rw [← slot_join r0 ha32 hb32, sepConj_assoc, hR0]; exact hmem
  refine X86WP.Loop.region_enter_at (b := ConLecheX86.F2.Prove.F7.DefeqStuck.b10o) (l := "defeq_stuck__open")
    (M := SepProp.Satisfies _) hb (X86WP.Loop.label_head hb rfl) (X86WP.Loop.fall_key _ _) hm ?_
  have hrd' : RdOK (((s.regs.rbp.toBitVec - s.regs.rbx.toBitVec) * 2#64 + 15#64 &&& 18446744073709551600#64) + s.regs.rsp.toBitVec) 48 := by rw [hr0]; exact hrd
  rw [← hr0]
  xrun hk stops (cuts V K n x R ra t)
  rw [hr0]
  have hrt : r0 + 40#64 = t.regs.rsp.toBitVec := by rw [hR0, hspt]; exact BitVec.sub_add_cancel _ _
  refine ConLecheX86.F2.Prove.F7.tail_exit_at V hlast x y σ φ
    (⟨(A.getD i 0#32).toNat, (B.getD i 0#32).toNat, x.a.d, x.a.a, x.a.b⟩ : DqLast.LQ) id hgeo hext hφ hpk (fun st h => Or.inl (Or.inl h)) ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (fun v σ2 h => dlGoal_last V K hi hbl hG h) rfl rfl (fun _ _ _ h => h)
  · intro mm hmm
    show mm ⊨ ((r0 + 40#64) ↦₆₄ ra.toBitVec) ∗ ((KCells V x.S x.B y ∗ KnotWords x.S x.lim φ x.e ∗ memRegion x.lo ((r0 + 40#64).toNat - x.lo.toNat)) ∗ R)
    rw [hrt]
    obtain ⟨w, hw⟩ := dl_back_sat V (x := x) (R := R) (ra := ra) (t := t) (y := y) (φ := φ) (r0 := r0) hp hroomlo hbl hR0 (m := mm) (by
      simp only [DlMemS]
      rw [← sepConj_assoc, slot_join r0 ha32 hb32, ← hR0]
      xsep hmm)
    exact ds_back V (hR0.trans hspt) hlo40 hw
  · exact UInt64.toBitVec_inj.mp hrt
  · exact ⟨rfl, rfl, rfl, rfl, h14, h15⟩
  · exact hkept
  · first | rfl | exact hdf
  · show (r0 + 40#64).toNat % 16 = 8
    rw [hrt]; lia
  · refine ⟨?_, ?_, ⟨hdi, hsi, hdx, rfl, ?_, ?_, hla.ext hext, hlb.ext hext, hne⟩, hrep, Nat.le_trans hφ hφn, Nat.le_trans hφ hφt, hlim, ?_⟩
    · show s.regs.r14.toBitVec = x.S; rw [h14]; exact hS
    · show s.regs.r15.toBitVec = x.B; rw [h15]; exact hB
    · exact hlA _ (dl_getD_mem (by lia))
    · exact hlB _ (dl_getD_mem (by lia))
    · show x.lo.toNat + 0 ≤ (r0 + 40#64).toNat; rw [hrt]; lia
  · refine ⟨hacc0.of_geom hgeo, trivial, ?_⟩
    show StackArea x.lo (r0 + 40#64); rw [hrt]; exact harea0

set_option maxHeartbeats 4000000 in
theorem dl_r_loop {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.DefeqStuck.code k) (n : Nat)
    (hK : KnotMeets V K n)
    (hrefl : ∀ fe f e d a σ, (K fe (f + 1) e).defeq d a a σ = .ok (true, σ))
    (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) (sp p : BitVec 64)
    (A B : List (BitVec 32)) (hfix : DlFix V x t sp p A B) (i : Nat) (σ : RState) (y : KImg V) (φ : Nat) :
    (dlcuts V K n x R ra t sp p A B).Region
      ((cuts V K n x R ra t).Tgt ((armC V K M3c.defeqStuckHF2 n).Outcome 0 x R ra t) 20) (.loop i σ y φ) := by
  obtain ⟨hspt, hp, hal, hslk, hbl, hk1, hkb, harea, hsr, hRA, hRB⟩ := hfix
  obtain ⟨⟨j, hb7h, hb7i⟩, -⟩ := dl_place hk
  intro s hpre m hmem
  obtain ⟨⟨hsp, hbx, hbp, h13, hr12, h14, h15, hdf, hkept⟩, hi, hst, hlA, hlB, hG⟩ := hpre
  obtain ⟨hS, hB, ⟨-, -, -, hla, hlb⟩, hrep0, hφn, hφt, hlim, -⟩ := hst.1
  obtain ⟨hacc0, -, -⟩ := hst.2.1
  have hrep : KRep V x.fe y σ := hst.2.2.1
  have hgeo : KGeom V x.x y := hst.2.2.2.1
  have hext : x.σ.store.Ext σ.store := hst.2.2.2.2.1
  have hφ : φ ≤ x.φ := hst.2.2.2.2.2.1
  have ha32 : x.a.a < 2 ^ 32 := hla.lt32 hrep0.1.wf
  have hb32 : x.a.b < 2 ^ 32 := hlb.lt32 hrep0.1.wf
  have hib : i < B.length := by lia
  have hroomlo : x.lo.toNat + roomSize A.length ≤ sp.toNat := by unfold cStackSlack at hslk; lia
  have hS' : s.regs.r14.toBitVec = x.S := by rw [h14]; exact hS
  have hacc := hacc0.of_geom hgeo
  obtain ⟨⟨hwS, -, -, -, -⟩, -, -, -, -⟩ := id hacc
  have hW64 : WrOK (s.regs.r14.toBitVec + 64#64) 8 := by rw [hS']; exact hwS.sub 64 8 (by lia)
  have hR64 : RdOK (s.regs.r14.toBitVec + 64#64) 8 := RdOK.of_wr hW64
  have hφ64 : φ < 2 ^ 64 := by
    have : fuelTop = 4611686018427387904 := rfl
    lia
  have hR0 : ((s.regs.rbp.toBitVec - s.regs.rbx.toBitVec) * 2#64 + 15#64 &&& 18446744073709551600#64) +
      s.regs.rsp.toBitVec = sp := dl_back_eq hp hbx hbp hsp hkb (by lia)
  have hrd0 : RdOK (((s.regs.rbp.toBitVec - s.regs.rbx.toBitVec) * 2#64 + 15#64 &&& 18446744073709551600#64) +
      s.regs.rsp.toBitVec) 4 := by rw [hR0]; simpa using hsr.sub 0 4 (by lia)
  have hrd4 : RdOK (((s.regs.rbp.toBitVec - s.regs.rbx.toBitVec) * 2#64 + 15#64 &&& 18446744073709551600#64) +
      s.regs.rsp.toBitVec + 4#64) 4 := by rw [hR0]; exact hsr.sub 4 4 (by lia)
  have hpN : p.toNat = sp.toNat - roomSize A.length := by
    rw [hp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    have := roomSize_le A.length; have := sp.isLt; lia
  have hea : p + BitVec.ofNat 64 (4 * i) = s.regs.rbx.toBitVec + s.regs.r13.toBitVec * 4#64 := by
    rw [hbx, h13]
    apply BitVec.eq_of_toNat_eq
    have := p.isLt
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_sub, BitVec.toNat_ofNat]
    lia
  have hbp' : s.regs.rbp.toBitVec = s.regs.rbx.toBitVec + BitVec.ofNat 64 (4 * A.length) := by
    first
      | (rw [hbp, hbx, show 8 * A.length = 4 * A.length + 4 * A.length by lia, BitVec.ofNat_add,
          BitVec.add_assoc])
      | (rw [hbp, hbx]; apply BitVec.eq_of_toNat_eq
         simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia)
  have heb : p + BitVec.ofNat 64 (4 * A.length) + BitVec.ofNat 64 (4 * i) =
      s.regs.rbp.toBitVec + s.regs.r13.toBitVec * 4#64 := by
    rw [hbp', BitVec.add_assoc s.regs.rbx.toBitVec,
      BitVec.add_comm (BitVec.ofNat 64 (4 * A.length)) (s.regs.r13.toBitVec * 4#64), ← BitVec.add_assoc, ← hea,
      BitVec.add_assoc p, BitVec.add_comm (BitVec.ofNat 64 (4 * A.length)) (BitVec.ofNat 64 (4 * i)),
      ← BitVec.add_assoc]
  have hRa : RdOK (s.regs.rbx.toBitVec + s.regs.r13.toBitVec * 4#64) 4 := by
    rw [← hea]; exact hRA.sub (4 * i) 4 (by lia)
  have hRb : RdOK (s.regs.rbp.toBitVec + s.regs.r13.toBitVec * 4#64) 4 := by
    rw [← heb]; exact hRB.sub (4 * i) 4 (by lia)
  have hm : SepProp.Satisfies (DlMemX V x R ra t sp p A B y φ
      (((s.regs.rbp.toBitVec - s.regs.rbx.toBitVec) * 2#64 + 15#64 &&& 18446744073709551600#64) +
        s.regs.rsp.toBitVec)
      (s.regs.rbx.toBitVec + s.regs.r13.toBitVec * 4#64) (s.regs.rbp.toBitVec + s.regs.r13.toBitVec * 4#64) i) m := by
    rw [← dlMemS_eq_X V hi hib hea heb, hR0]; exact hmem
  simp only [DlMemX, KnotWords, LimitCell, FuelCell, TowerCell] at hm
  rw [← hS'] at hm
  refine X86WP.Loop.region_enter_at (b := ConLecheX86.F2.Prove.F7.DefeqStuck.b7h) (l := "defeq_stuck__dl_loop")
    (M := SepProp.Satisfies _) hb7h (X86WP.Loop.label_head hb7h rfl) (X86WP.Loop.fall_key _ _) hm ?_
  xrun hk stops (cuts V K n x R ra t)
  · xend
    first
      | exact Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end V ConLecheX86.Prove.Exit.GiveUp.exhausted h14 h15 hdf
          hkept (room_end_any hm (by xent)))
      | exact ConLecheX86.F2.Prove.F7.rmC.out_end V ConLecheX86.Prove.Exit.GiveUp.exhausted h14 h15 hdf hkept
          (room_end_any hm (by xent))
  · have heq : A.getD i 0#32 = B.getD i 0#32 := by assumption
    have hb : (BitVec.ofNat 64 φ).ult 1#64 = false := by assumption
    have h1 : 1 ≤ φ := ConLecheX86.F2.Prove.F7.Offset.dl_fuel_pos hb hφ64
    have hq : (K x.fe n x.e).defeq x.a.d (A.getD i 0#32).toNat (B.getD i 0#32).toNat σ = .ok (true, σ) := by
      obtain ⟨f, hf⟩ : ∃ f, n = f + 1 := ⟨n - 1, by lia⟩
      rw [hf, ← heq]
      exact hrefl x.fe f x.e x.a.d _ σ
    refine X86WP.Loop.nil_exit (X86WP.Loop.label_head hb7i rfl) ?_
    xcut (.next i σ y (φ - 1))
    case pre =>
      exact ⟨⟨hsp, hbx, hbp, h13, hr12, h14, h15, hdf, hkept⟩, hi,
        ⟨hst.1, hst.2.1, hst.2.2.1, hst.2.2.2.1, hst.2.2.2.2.1, Nat.le_trans (Nat.sub_le φ 1) hφ, hst.2.2.2.2.2.2⟩,
        hlA, hlB, dlGoal_true V K hi hib hq hG⟩
    case mem =>
      show SepProp.Satisfies (DlMem V x R ra t sp p A B y (φ - 1)) _
      rw [ConLecheX86.F2.Prove.F7.Offset.dl_fuel_sub1 h1 hφ64] at hm
      rw [dlMem_eq_S V hR0, dlMemS_eq_X V hi hib hea heb]
      simp only [DlMemX, KnotWords, LimitCell, FuelCell, TowerCell]
      rw [← hS']
      xsep hm
    case meas => first | lia | (simp only [dlcuts]; lia) | (dsimp only [dlcuts]; lia)
  · have hne : (A.getD i 0#32 == B.getD i 0#32) = false := by assumption
    have h1 : s.regs.r13.toBitVec = 18446744073709551615#64 := by assumption
    have hik : i + 1 = A.length := by
      have e := congrArg BitVec.toNat h1
      rw [h13] at e
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at e
      lia
    xcut (.last i σ y φ)
    case pre =>
      exact ⟨⟨hsp, hbx, hbp, h13, hr12, h14, h15, hdf, hkept⟩, hik, hst, hlA, hlB, hG, fun e => absurd (BitVec.eq_of_toNat_eq e) (by simpa using hne),
        ConLecheX86.F2.Prove.F7.Offset.zx3264 _, ConLecheX86.F2.Prove.F7.Offset.zx3264 _, hr12⟩
    case mem =>
      show SepProp.Satisfies (DlMem V x R ra t sp p A B y φ) _
      rw [dlMem_eq_S V hR0, dlMemS_eq_X V hi hib hea heb]
      simp only [DlMemX, KnotWords, LimitCell, FuelCell, TowerCell]
      rw [← hS']
      xsep hm
    case meas => first | lia | (simp only [dlcuts]; lia) | (dsimp only [dlcuts]; lia)
  · have hmr : memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat) = memRegion x.lo (p.toNat - x.lo.toNat) := by
      rw [hsp]
    refine ConLecheX86.F2.Prove.F7.wpS_callK V (by xtgt) hK.defeq
      ⟨x.S, x.B, x.fe, y, σ, φ, x.e, x.lo, x.lim, (⟨(A.getD i 0#32).toNat, (B.getD i 0#32).toNat, x.a.d⟩ : HHD)⟩
      (F := DlFrame V x R ra t sp p A B
        (((s.regs.rbp.toBitVec - s.regs.rbx.toBitVec) * 2#64 + 15#64 &&& 18446744073709551600#64) +
          s.regs.rsp.toBitVec)
        (s.regs.rbx.toBitVec + s.regs.r13.toBitVec * 4#64) (s.regs.rbp.toBitVec + s.regs.r13.toBitVec * 4#64) i)
      ?hmem ?h14 ?h15 ?hregs hrep (Nat.le_trans hφ hφn) (Nat.le_trans hφ hφt) hlim ?hneed hacc trivial ?harea ?hal
      hdf ?hret ?hend
    case hmem =>
      simp only [KAt, DlFrame, KnotWords, LimitCell, FuelCell, TowerCell, emp_sepConj]
      rw [hmr, ← hS']
      xent
    case h14 => exact hS'
    case h15 => show _ = x.B; rw [h15]; exact hB
    case hregs =>
      first
        | exact ⟨ConLecheX86.F2.Prove.F7.Offset.zx3264 _, ConLecheX86.F2.Prove.F7.Offset.zx3264 _, hr12,
            hlA _ (dl_getD_mem hi), hlB _ (dl_getD_mem hib)⟩
        | (simp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
           exact ⟨ConLecheX86.F2.Prove.F7.Offset.zx3264 _, ConLecheX86.F2.Prove.F7.Offset.zx3264 _, hr12,
             hlA _ (dl_getD_mem hi), hlB _ (dl_getD_mem hib)⟩)
    case hneed =>
      show x.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat
      rw [hsp, hpN]; have := roomSize_le A.length; unfold cStackSlack at hslk; lia
    case harea => show StackArea x.lo (s.regs.rsp.toBitVec - 8#64); rw [hsp]; exact harea
    case hal =>
      show s.regs.rsp.toBitVec.toNat % 16 = 0
      rw [hsp, hpN]; have := roomSize_mod A.length; have := roomSize_le A.length
      unfold cStackSlack at hslk; lia
    case hend =>
      intro ra' a' s' hg' hm'
      exact Runs.done (Or.inl (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg' h14 h15 hkept
        (room_end_any hm' (by simp only [DlFrame]; xent)))))
    case hret =>
      intro s3 v3 σ3 x3 φ3 hq3 hres3 hrep3 hgeo3 hext3 hφ3 hpk3
      simp only [KAt, DlFrame, emp_sepConj]
      xrun hk stops (cuts V K n x R ra t)
      · have hv3 : v3 = true := resB_true hres3 (by assumption)
        subst hv3
        xcut (.next i σ3 x3 φ3)
        case pre =>
          exact ⟨⟨hsp, hbx, hbp, h13, hr12, h14, h15, rfl, hkept⟩, hi,
            ⟨hst.1, hst.2.1, hrep3, hgeo.trans hgeo3, hext.trans hext3, Nat.le_trans hφ3 hφ,
              ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext3 hst.2.2.2.2.2.2.1 hpk3, hst.2.2.2.2.2.2.2⟩,
            fun c hc => (hlA c hc).ext hext3, fun c hc => (hlB c hc).ext hext3, dlGoal_true V K hi hib hq3 hG⟩
        case mem =>
          show SepProp.Satisfies (DlMem V x R ra t sp p A B x3 φ3) _
          rw [hmr] at hm
          rw [dlMem_eq_S V hR0, dlMemS_eq_X V hi hib hea heb]
          simp only [DlMemX]
          xsep hm
        case meas => first | lia | (simp only [dlcuts]; lia) | (dsimp only [dlcuts]; lia)
      · have hv3 : v3 = false := resB_false hres3 (by
          first
            | (rw [← beq_iff_eq]; assumption)
            | assumption
            | simp_all)
        subst hv3
        refine dl_exit_outer (C := cuts V K n x R ra t) (Cut.irrel σ3 x3 φ3) rfl fun m3 hm3 => ⟨?_, ?_, ?_⟩
        · refine ⟨⟨hR0.trans hspt, dl_zx32 ha32, dl_zx32 hb32, hr12, h14, h15, rfl, hkept, ?_⟩,
            ⟨hst.1, hst.2.1, hrep3, hgeo.trans hgeo3, hext.trans hext3, Nat.le_trans hφ3 hφ,
              ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext3 hst.2.2.2.2.2.2.1 hpk3, hst.2.2.2.2.2.2.2⟩,
            dlGoal_false V K hi hib hq3 hG⟩
          show (((s.regs.rbp.toBitVec - s.regs.rbx.toBitVec) * 2#64 + 15#64 &&& 18446744073709551600#64) +
            s.regs.rsp.toBitVec).toNat % 16 = 0
          rw [hR0]; exact hal
        · refine dl_back_sat V hp hroomlo hbl hR0 ?_
          rw [dlMemS_eq_X V hi hib hea heb]
          simp only [DlMemX]
          rw [hmr] at hm3
          xsep hm3
        · exact (by decide : (10 : Nat) < 20)

set_option maxHeartbeats 1000000 in
theorem room_tail {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.DefeqStuck.code k) (n : Nat)
    (hK : KnotMeets V K n)
    (hlast : (DqLast.lastC V K n).Meets 0 (Kraken.Labels.label! "dq_last"))
    (hrefl : ∀ fe f e d a σ, (K fe (f + 1) e).defeq d a a σ = .ok (true, σ))
    (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t s : MachineData)
    (σ : RState) (xi : KImg V) (φ : Nat) (as₁ as₂ : List Handle)
    (Q : MachineData → Prop)
    (hregs : DsRegs V x t s) (hst : DsState V K n x t σ xi φ)
    (hr13 : s.regs.r13.toBitVec.toNat = as₁.length)
    (hrcx : s.regs.rcx.toBitVec.toNat = 16 * ((8 * as₁.length + 15) / 16))
    (ha1 : Red.appArgsAccS σ.store x.a.a [] = some as₁)
    (ha2 : Red.appArgsAccS σ.store x.a.b [] = some as₂)
    (hna : Red.numArgsS σ.store x.a.a 0 = some as₁.length)
    (hnb : Red.numArgsS σ.store x.a.b 0 = some as₂.length)
    (hlen : as₂.length = as₁.length)
    (htr : ∀ σ', defEqListH x.fe x.e (K x.fe n x.e) x.a.d as₁ as₂ σ = .ok (true, σ') →
      TrueTail V K n x σ')
    (htail : ∀ σ', defEqListH x.fe x.e (K x.fe n x.e) x.a.d as₁ as₂ σ = .ok (false, σ') →
      StuckTail V K n x σ')
    (hQ : ∀ sd : MachineData, Runs (Kraken.Labels.label! "defeq_stuck__wm2f0l") sd
      ((cuts V K n x R ra t).Tgt ((armC V K M3c.defeqStuckHF2 n).Outcome 0 x R ra t) 20) → Q sd)
    (hk1p : 1 ≤ as₁.length) :
    wpS ConLecheX86.F2.Prove.F7.DefeqStuck.b7 Q
      (fun a s' => Runs a s' ((cuts V K n x R ra t).Tgt
        ((armC V K M3c.defeqStuckHF2 n).Outcome 0 x R ra t) 20))
      s (SepProp.Satisfies (DsMemAB V x R ra t s.regs.rsp.toBitVec xi φ)) := by
  obtain ⟨hsp, hbx, hbp, hr12, h14, h15, hdf, hkept, hal⟩ := hregs
  have hX := room_hX7 hk
  have hb7f' : XInfixAt (ConLecheX86.Hand.Prove.F5.InlineLoops.BxSp.fillBlk "defeq_stuck__wm2f0l" ++ rest7f) ((k + (ConLecheX86.F2.Prove.F7.DefeqStuck.b0 ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b1 ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b4 ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b4a ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b5).length + (ConLecheX86.F2.Prove.F7.DefeqStuck.b6o ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b6p ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b6 ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b6a ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b6k ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b6b ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b6m).length) + ConLecheX86.F2.Prove.F7.DefeqStuck.b7.length) :=
    b7f_eq ▸ X86WP.Loop.infix_right_at (X86WP.infix_append_left (X86WP.infix_append_left
      (X86WP.infix_append_left (X86WP.infix_append_left hX)))) rfl
  have he7f : (k + (ConLecheX86.F2.Prove.F7.DefeqStuck.b0 ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b1 ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b4 ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b4a ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b5).length + (ConLecheX86.F2.Prove.F7.DefeqStuck.b6o ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b6p ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b6 ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b6a ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b6k ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b6b ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b6m).length) + ConLecheX86.F2.Prove.F7.DefeqStuck.b7.length + (ConLecheX86.Hand.Prove.F5.InlineLoops.BxSp.fillBlk "defeq_stuck__wm2f0l").length + rest7f.length =
      (k + (ConLecheX86.F2.Prove.F7.DefeqStuck.b0 ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b1 ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b4 ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b4a ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b5).length + (ConLecheX86.F2.Prove.F7.DefeqStuck.b6o ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b6p ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b6 ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b6a ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b6k ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b6b ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b6m).length) + ConLecheX86.F2.Prove.F7.DefeqStuck.b7.length + ConLecheX86.F2.Prove.F7.DefeqStuck.b7f.length := by
    simp only [b7f_eq, List.length_append]; lia
  have hb7g0 : XInfixAt ConLecheX86.F2.Prove.F7.DefeqStuck.b7g ((k + (ConLecheX86.F2.Prove.F7.DefeqStuck.b0 ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b1 ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b4 ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b4a ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b5).length + (ConLecheX86.F2.Prove.F7.DefeqStuck.b6o ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b6p ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b6 ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b6a ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b6k ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b6b ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b6m).length) + ConLecheX86.F2.Prove.F7.DefeqStuck.b7.length + ConLecheX86.F2.Prove.F7.DefeqStuck.b7f.length) :=
    X86WP.Loop.infix_right_at (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left hX)))
      (by simp only [List.length_append]; lia)
  have hb7g' : XInfixAt (ConLecheX86.Hand.Prove.F5.InlineLoops.BpBx.fillBlk "defeq_stuck__wm2f1l" ++ rest7g) ((k + (ConLecheX86.F2.Prove.F7.DefeqStuck.b0 ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b1 ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b4 ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b4a ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b5).length + (ConLecheX86.F2.Prove.F7.DefeqStuck.b6o ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b6p ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b6 ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b6a ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b6k ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b6b ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b6m).length) + ConLecheX86.F2.Prove.F7.DefeqStuck.b7.length + ConLecheX86.F2.Prove.F7.DefeqStuck.b7f.length) :=
    b7g_eq ▸ hb7g0
  have he7g : (k + (ConLecheX86.F2.Prove.F7.DefeqStuck.b0 ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b1 ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b4 ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b4a ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b5).length + (ConLecheX86.F2.Prove.F7.DefeqStuck.b6o ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b6p ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b6 ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b6a ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b6k ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b6b ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b6m).length) + ConLecheX86.F2.Prove.F7.DefeqStuck.b7.length + ConLecheX86.F2.Prove.F7.DefeqStuck.b7f.length + (ConLecheX86.Hand.Prove.F5.InlineLoops.BpBx.fillBlk "defeq_stuck__wm2f1l").length + rest7g.length =
      (k + (ConLecheX86.F2.Prove.F7.DefeqStuck.b0 ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b1 ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b4 ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b4a ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b5).length + (ConLecheX86.F2.Prove.F7.DefeqStuck.b6o ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b6p ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b6 ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b6a ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b6k ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b6b ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b6m).length) + ConLecheX86.F2.Prove.F7.DefeqStuck.b7.length + ConLecheX86.F2.Prove.F7.DefeqStuck.b7f.length + ConLecheX86.F2.Prove.F7.DefeqStuck.b7g.length := by
    simp only [b7g_eq, List.length_append]; lia
  have hb7h0 : XInfixAt ConLecheX86.F2.Prove.F7.DefeqStuck.b7h ((k + (ConLecheX86.F2.Prove.F7.DefeqStuck.b0 ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b1 ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b4 ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b4a ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b5).length + (ConLecheX86.F2.Prove.F7.DefeqStuck.b6o ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b6p ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b6 ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b6a ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b6k ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b6b ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b6m).length) + ConLecheX86.F2.Prove.F7.DefeqStuck.b7.length + ConLecheX86.F2.Prove.F7.DefeqStuck.b7f.length + ConLecheX86.F2.Prove.F7.DefeqStuck.b7g.length) :=
    X86WP.Loop.infix_right_at (X86WP.infix_append_left (X86WP.infix_append_left hX))
      (by simp only [List.length_append]; lia)
  obtain ⟨hS, hB, ⟨-, -, -, hla, hlb⟩, hrep0, hφn, hφt, hlim, -⟩ := hst.1
  obtain ⟨hacc0, -, harea⟩ := hst.2.1
  have hrepσ : KRep V x.fe xi σ := hst.2.2.1
  have hgeo : KGeom V x.x xi := hst.2.2.2.1
  have hext : x.σ.store.Ext σ.store := hst.2.2.2.2.1
  have hφ : φ ≤ x.φ := hst.2.2.2.2.2.1
  have hext_pk : ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store σ.store x.x.img xi.img := hst.2.2.2.2.2.2.1
  have hslack : x.lo.toNat + cStackSlack ≤ t.regs.rsp.toBitVec.toNat := hst.2.2.2.2.2.2.2
  have hrlt := t.regs.rsp.toBitVec.isLt
  have h48 : x.lo.toNat + 48 ≤ t.regs.rsp.toBitVec.toNat := by
    unfold cStackSlack at hslack; lia
  have hspn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 40 := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hS' : s.regs.r14.toBitVec = x.S := by rw [h14]; exact hS
  obtain ⟨hsr0, hsw0⟩ := harea.guard (slack := 40) (by lia)
  have hsr : RdOK s.regs.rsp.toBitVec 48 := by rw [hsp]; exact hsr0
  have hsw : WrOK s.regs.rsp.toBitVec 48 := by rw [hsp]; exact hsw0
  have hSw : WrOK s.regs.r14.toBitVec 4096 := hS' ▸ hacc0.1.1
  have hSr : RdOK s.regs.r14.toBitVec 4096 := RdOK.of_wr hSw
  simp only [DsMemAB, KnotWords, LimitCell, FuelCell, TowerCell]
  rw [← hS']
  xrun hk
  · xend
    exact ConLecheX86.F2.Prove.F7.rmC.out_end V ConLecheX86.Prove.Exit.GiveUp.exhausted h14 h15 hdf hkept
      (room_end_any hm (by xent))
  case ht =>
    xend
    exact ConLecheX86.F2.Prove.F7.rmC.out_end V ConLecheX86.Prove.Exit.GiveUp.exhausted h14 h15 hdf hkept
      (room_end_any hm (by xent))
  have hlt1 : s.regs.rsp.toBitVec.ult x.lim = false := by assumption
  have hlt2 : BitVec.ult (s.regs.rsp.toBitVec - x.lim) s.regs.rcx.toBitVec = false := by assumption
  simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hlt1 hlt2
  have hsub : (s.regs.rsp.toBitVec - x.lim).toNat = s.regs.rsp.toBitVec.toNat - x.lim.toNat := by
    simp only [BitVec.toNat_sub]; have := x.lim.isLt; lia
  have hroom : x.lim.toNat + roomSize as₁.length ≤ s.regs.rsp.toBitVec.toNat := by
    unfold roomSize; lia
  have hroomlo : x.lo.toNat + roomSize as₁.length ≤ s.regs.rsp.toBitVec.toNat := by lia
  have hcb : s.regs.rcx.toBitVec = BitVec.ofNat 64 (roomSize as₁.length) := by
    apply BitVec.eq_of_toNat_eq
    rw [hrcx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold roomSize; lia)]
    unfold roomSize; rfl
  have hP : (s.regs.rsp.toBitVec - s.regs.rcx.toBitVec).toNat
      = s.regs.rsp.toBitVec.toNat - roomSize as₁.length := by
    rw [hcb]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hmod := roomSize_mod as₁.length
  have hge := roomSize_ge as₁.length
  have ha32 : x.a.a < 2 ^ 32 := hla.lt32 hrep0.1.wf
  have hb32 : x.a.b < 2 ^ 32 := hlb.lt32 hrep0.1.wf
  have hlaσ : LiveE σ.store x.a.a := hla.ext hext
  have hlbσ : LiveE σ.store x.a.b := hlb.ext hext
  have hslack' : x.lo.toNat + cStackSlack + roomSize as₁.length ≤ s.regs.rsp.toBitVec.toNat := by lia
  have hareaC : StackArea x.lo (s.regs.rsp.toBitVec - s.regs.rcx.toBitVec - 8#64) := by
    have hbel := harea.below (n := 48 + roomSize as₁.length) (by unfold cStackSlack at hslack'; lia)
    refine cast (congrArg _ ?_) hbel
    apply BitVec.eq_of_toNat_eq
    rw [hcb, hsp]
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    unfold cStackSlack at hslack'
    lia
  have halC : (s.regs.rsp.toBitVec - s.regs.rcx.toBitVec).toNat % 16 = 0 := by rw [hP]; lia
  have hlo8C : x.lo.toNat + 8 ≤ (s.regs.rsp.toBitVec - s.regs.rcx.toBitVec).toNat := by
    rw [hP]; unfold cStackSlack at hslack'; lia
  refine wpS_room_carve (lo := x.lo) (r := s.regs.rsp.toBitVec) (c := s.regs.rcx.toBitVec)
    (k := as₁.length) (F := ?F1) hroomlo hcb (by xent) fun us vs hul hvl => ?_
  have hwrA : WrOK (s.regs.rsp.toBitVec - s.regs.rcx.toBitVec) (4 * as₁.length) := by
    refine harea.2.2.within ?_
    rw [BitVec.toNat_sub, hP]; have := x.lo.isLt; lia
  refine wpS_nil_exitK hQ ?_
  refine ConLecheX86.F2.Prove.F7.FillBxSp.exitS_fillK V hb7f' he7f x xi σ φ emp x.a.a
    (s.regs.rsp.toBitVec - s.regs.rcx.toBitVec) as₁.length us
    (F := ConLecheX86.Prove.Store.pointsToWords32
        (s.regs.rsp.toBitVec - s.regs.rcx.toBitVec + BitVec.ofNat 64 (4 * as₁.length)) vs ∗
      memRegion (s.regs.rsp.toBitVec - s.regs.rcx.toBitVec + BitVec.ofNat 64 (8 * as₁.length))
        (roomSize as₁.length - 8 * as₁.length) ∗
      (s.regs.rsp.toBitVec ↦₃₂ BitVec.ofNat 32 x.a.a) ∗
        ((s.regs.rsp.toBitVec + 4#64) ↦₃₂ BitVec.ofNat 32 x.a.b) ∗
      ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗
      ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
      ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
      ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
      (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ R)
    ?hmem ?h15 ?hrdi ?hrsi ?hrdx hk1p hna ?hold ?hbuf hwrA hrepσ ?hacc ?hret
  case hmem =>
    rw [hS']
    simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell, emp_sepConj]
    xent
  case h15 => show s.regs.r15.toBitVec = x.B; rw [h15]; exact hB
  case hrdi => exact hbx
  case hrsi => rfl
  case hrdx => exact hr13
  case hold => exact hul
  case hbuf => rw [hP]; lia
  case hacc => exact hacc0.of_geom hgeo
  case hret =>
    intro s1 args1 hargs1
    have hargs : args1 = as₁ := by rw [ha1] at hargs1; exact (Option.some.inj hargs1).symm
    subst hargs
    simp only [KAt, emp_sepConj]
    xrun hk stops ["defeq_stuck__wm2f1l"]
    try refine X86WP.Loop.nil_exit (X86WP.Loop.label_head hb7g0 rfl) ?_
    have hmulb : s.regs.r13.toBitVec * 4#64 = BitVec.ofNat 64 (4 * args1.length) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hr13]
      lia
    have hPB : (s.regs.rsp.toBitVec - s.regs.rcx.toBitVec +
        BitVec.ofNat 64 (4 * args1.length)).toNat
        = s.regs.rsp.toBitVec.toNat - roomSize args1.length + 4 * args1.length := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hP]
      lia
    have hwrB : WrOK (s.regs.rsp.toBitVec - s.regs.rcx.toBitVec +
        BitVec.ofNat 64 (4 * args1.length)) (4 * args1.length) := by
      refine harea.2.2.within ?_
      rw [BitVec.toNat_sub, hPB]; have := x.lo.isLt; lia
    refine ConLecheX86.F2.Prove.F7.FillBpBx.exitS_fillK V hb7g' he7g x xi σ φ emp x.a.b
      (s.regs.rsp.toBitVec - s.regs.rcx.toBitVec + BitVec.ofNat 64 (4 * args1.length))
      args1.length vs
      (F := ConLecheX86.Prove.Store.pointsToWords32 (s.regs.rsp.toBitVec - s.regs.rcx.toBitVec)
          (args1.map (BitVec.ofNat 32)) ∗
        memRegion (s.regs.rsp.toBitVec - s.regs.rcx.toBitVec + BitVec.ofNat 64 (8 * args1.length))
          (roomSize args1.length - 8 * args1.length) ∗
        (s.regs.rsp.toBitVec ↦₃₂ BitVec.ofNat 32 x.a.a) ∗
        ((s.regs.rsp.toBitVec + 4#64) ↦₃₂ BitVec.ofNat 32 x.a.b) ∗
        ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
        (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ R)
      ?hmem2 ?h152 ?hrdi2 ?hrsi2 ?hrdx2 hk1p (hlen ▸ hnb) hvl ?hbuf2 hwrB hrepσ ?hacc2 ?hret2
    case hmem2 =>
      simp only [KAt, emp_sepConj]
      xent
    case h152 => show s.regs.r15.toBitVec = x.B; rw [h15]; exact hB
    case hrdi2 => exact hbp
    case hrsi2 => rw [hmulb]
    case hrdx2 => exact hr13
    case hbuf2 => rw [hPB]; lia
    case hacc2 => exact hacc0.of_geom hgeo
    case hret2 =>
      intro s2 args2 hargs2
      have hargs2' : args2 = as₂ := by rw [ha2] at hargs2; exact (Option.some.inj hargs2).symm
      have hl2 : args2.length = args1.length := by rw [hargs2']; exact hlen
      simp only [KAt, emp_sepConj]
      xrun hk stops ["defeq_stuck__dl_loop"]
      try refine X86WP.Loop.nil_exit (X86WP.Loop.label_head hb7h0 rfl) ?_
      refine X86WP.Loop.exit_runs fun m3 hm3 => ?_
      have hfix : DlFix V x t s.regs.rsp.toBitVec (s.regs.rsp.toBitVec - s.regs.rcx.toBitVec)
          (args1.map (BitVec.ofNat 32)) (args2.map (BitVec.ofNat 32)) := by
        refine ⟨hsp, by rw [List.length_map, hcb], hal, by rw [List.length_map]; exact hslack',
          by rw [List.length_map, List.length_map, hl2], by rw [List.length_map]; exact hk1p,
          by rw [List.length_map]; unfold cStackSlack at hslack'; lia, hareaC, hsr,
          by rw [List.length_map]; exact RdOK.of_wr hwrA, by rw [List.length_map]; exact RdOK.of_wr hwrB⟩
      have hrt1 : (args1.map (BitVec.ofNat 32)).map BitVec.toNat = args1 :=
        room_map_roundtrip hrepσ.1.wf2 (room_appArgs_live hrepσ.1.wf2 x.a.a [] ha1 (by simp))
      have hrt2 : (args2.map (BitVec.ofNat 32)).map BitVec.toNat = as₂ := by
        rw [hargs2']
        exact room_map_roundtrip hrepσ.1.wf2 (room_appArgs_live hrepσ.1.wf2 x.a.b [] ha2 (by simp))
      refine (dlcuts V K n x R ra t s.regs.rsp.toBitVec (s.regs.rsp.toBitVec - s.regs.rcx.toBitVec)
          (args1.map (BitVec.ofNat 32)) (args2.map (BitVec.ofNat 32))).runs_label
        (fun j => match j with
          | .loop i σ' y φ' => dl_r_loop V K hk n hK hrefl x R ra t _ _ _ _ hfix i σ' y φ'
          | .next i σ' y φ' => dl_r_next V K hk n x R ra t _ _ _ _ hfix i σ' y φ'
          | .last i σ' y φ' => dl_r_last V K hk n hlast x R ra t _ _ _ _ hfix i σ' y φ')
        (.loop 0 σ xi φ) rfl ?pre ?mem
      case pre =>
        refine ⟨⟨?rsp, ?rbx, ?rbp, ?r13, ?r12, ?r14, ?r15, ?df, ?kept⟩, by rw [List.length_map]; lia, hst,
          room_map_live hrepσ.1.wf2 (room_appArgs_live hrepσ.1.wf2 x.a.a [] ha1 (by simp)), ?lb, ?goal⟩
        case lb =>
          rw [hargs2']
          exact room_map_live hrepσ.1.wf2 (room_appArgs_live hrepσ.1.wf2 x.a.b [] ha2 (by simp))
        case goal =>
          refine ⟨fun σ' h => htr σ' ?_, fun σ' h => htail σ' ?_⟩ <;>
            simpa only [List.drop_zero, hrt1, hrt2] using h
        case rsp => first | rfl | assumption
        case rbx =>
          rw [List.length_map]
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hr13, Nat.reducePow, Nat.reduceMod]
          lia
        case rbp =>
          rw [List.length_map]
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hr13]
          lia
        case r13 =>
          rw [List.length_map]
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_neg, BitVec.toNat_sub, BitVec.toNat_ofNat, hr13]
          lia
        case r12 => exact hr12
        case r14 => exact h14
        case r15 => exact h15
        case df => first | rfl | exact hdf | assumption
        case kept => first | exact hkept | assumption
      case mem =>
        show SepProp.Satisfies (DlMem V x R ra t _ _ _ _ xi φ) m3
        simp only [DlMem, DlMemS, List.length_map]
        xsep hm3

end ConLecheX86.F2.Prove.F7.DefeqStuck
