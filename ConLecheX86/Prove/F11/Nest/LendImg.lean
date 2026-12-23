import ConLecheX86.Prove.F11.Nest.LendDrop
import ConLecheX86.Prove.F11.RoomRegain
import ConLecheX86.Prove.F11.Cells233

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open Kraken.X64.Stack Kraken.X64.SysV
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11

namespace ConLecheX86.Prove.F11.Nest

open X86WP.Heap.Lend

/-! ## The read-only image of room bytes is room bytes -/

/-- **The lent part's read-only image beside the kept rest is room bytes** when the whole was. -/
theorem img_roomBytes {h₁ h₂ : Heap} {base : BitVec 64} {len : Nat}
    (hown : (RoomBytes base len).holds (h₁.union h₂)) :
    exactly (roImage h₁) ∗ exactly h₂ ⊢ RoomBytes base len := by
  rintro _ ⟨a, b, -, rfl, ha, hb⟩
  have ea : a = roImage h₁ := ha
  have eb : b = h₂ := hb
  rw [ea, eb]
  obtain ⟨g, hg⟩ := hown
  have hg' : h₁.union h₂ = roomHeap base len g := hg
  refine ⟨fun x => match (roImage h₁).phys x with
    | some c => c
    | none => g x, ?_⟩
  apply Heap.ext
  · funext x
    have hx := congrArg (fun h : Heap => h.phys x) hg'
    simp only [Heap.union_phys, roomHeap_phys] at hx ⊢
    by_cases hr : InRegion base len x
    · rw [if_pos hr] at hx ⊢
      rw [roImage_phys]
      cases h1 : h₁.phys x with
      | none =>
        rw [h1, Option.none_or] at hx
        simp only [Option.none_or]
        exact hx
      | some c =>
        cases c with
        | rw v => rfl
        | ro v => rfl
    · rw [if_neg hr] at hx ⊢
      rw [roImage_phys]
      cases h1 : h₁.phys x with
      | none =>
        rw [h1, Option.none_or] at hx
        simp only [Option.none_or]
        exact hx
      | some c =>
        rw [h1] at hx
        simp at hx
  · funext x
    have hx := congrArg (fun h : Heap => h.mapped x) hg'
    have hx' : (h₁.mapped x || h₂.mapped x) = false := hx
    show ((roImage h₁).mapped x || h₂.mapped x) = false
    rw [roImage_mapped, Bool.false_or]
    exact (Bool.or_eq_false_iff.mp hx').2

/-! ## Lending with the image kept -/

/-- **`Lend.core` with the lent cells' image handed back as room bytes**: from the caller's `Own ∗ Q` with frame
`R` at the call, the callee's `Lent ∗ Q` with a frame `R''` that gives back `RoomBytes base len ∗ R` beside ANY
post. The construction is `Lend.core`'s, without its frame restriction, which only its
third clause needs. -/
theorem core_img {Own Lent Q R : SepProp} {base : BitVec 64} {len : Nat} {m0 : Mem 64}
    (hlend : Lends Own Lent) (hreg : Own ⊢ RoomBytes base len) (h0 : m0 ⊨ (Own ∗ Q) ∗ R) :
    ∃ R'' : SepProp, (m0 ⊨ (Lent ∗ Q) ∗ R'') ∧
      (∀ (m : Mem 64) (X : SepProp), (m ⊨ X ∗ R'') → m ⊨ X ∗ (RoomBytes base len ∗ R)) := by
  rw [sepConj_assoc] at h0
  obtain ⟨ho, hOwn, h1⟩ := sat_narrow h0
  obtain ⟨h₁, h₂, hd12, rfl, hp, hl, hLent, hsub⟩ := hlend ho hOwn
  have h2 : m0 ⊨ exactly h₁ ∗ (exactly h₂ ∗ (Q ∗ R)) := by
    have := Satisfies.mono (sepConj_mono_left (exactly_union_split hd12)) h1
    rwa [sepConj_assoc] at this
  have h4 := sat_toRO hp h2
  have hro : ∀ a c, (roImage h₁).phys a = some c → ∃ b, c = .ro b := fun _ _ hc => roImage_cells_ro hp hc
  have h5 := Satisfies.mono (sepConj_mono_left (exactly_dup hro hsub)) h4
  refine ⟨exactly (roImage h₁) ∗ (exactly h₂ ∗ R), ?_, ?_⟩
  · have e : ((exactly hl ∗ exactly (roImage h₁)) ∗ (exactly h₂ ∗ (Q ∗ R))) =
        ((exactly hl ∗ Q) ∗ (exactly (roImage h₁) ∗ (exactly h₂ ∗ R))) := by
      rw [sepConj_assoc (exactly hl) (exactly (roImage h₁)), sepConj_assoc (exactly hl) Q,
        sepConj_left_comm (exactly h₂) Q, sepConj_left_comm (exactly (roImage h₁)) Q]
    rw [e] at h5
    exact Satisfies.mono (sepConj_mono_left (sepConj_mono_left (exactly_le hLent))) h5
  · intro m X hm
    rw [← sepConj_assoc (exactly (roImage h₁))] at hm
    exact Satisfies.mono (sepConj_mono_right (sepConj_mono_left (img_roomBytes (hreg _ hOwn)))) hm

/-- The frame of `core_img`, for every memory: some frame with its clause. -/
def lendFrameImg (base : BitVec 64) (len : Nat) (R : SepProp) : SepProp :=
  ∃∗ F : {F : SepProp // ∀ (m : Mem 64) (X : SepProp), (m ⊨ X ∗ F) → m ⊨ X ∗ (RoomBytes base len ∗ R)},
    F.val

/-- `core_img` with the one frame `lendFrameImg` (as `Lend.core_frame` is `Lend.core` with `lendFrame`). -/
theorem core_frame_img {Own Lent Q R : SepProp} {base : BitVec 64} {len : Nat}
    (hlend : Lends Own Lent) (hreg : Own ⊢ RoomBytes base len) :
    (∀ m0 : Mem 64, (m0 ⊨ (Own ∗ Q) ∗ R) → m0 ⊨ (Lent ∗ Q) ∗ lendFrameImg base len R) ∧
    (∀ (m : Mem 64) (X : SepProp), (m ⊨ X ∗ lendFrameImg base len R) → m ⊨ X ∗ (RoomBytes base len ∗ R)) := by
  refine ⟨fun m0 h0 => ?_, fun m X hm => ?_⟩
  · obtain ⟨R'', hstart, hback⟩ := core_img hlend hreg h0
    exact Satisfies.mono (sepConj_mono_right
      (sepExists_intro (P := fun F : {F : SepProp // ∀ (m : Mem 64) (X : SepProp), (m ⊨ X ∗ F) →
        m ⊨ X ∗ (RoomBytes base len ∗ R)} => F.val) ⟨R'', hback⟩)) hstart
  · rw [lendFrameImg, sepConj_sepExists] at hm
    obtain ⟨hh, ⟨F, hF⟩, hk⟩ := hm
    exact F.2 m X ⟨hh, hF, hk⟩

/-- **The contract of a call that lends `Own` and gets its bytes back as room bytes**: the caller passes
`Own ∗ Q`; at the return it has the callee's own post and `RoomBytes base len`. Arguments, results and the
other ends are the callee's. -/
def lendImgC {α : Type} (c : Contract α) (Own Q : α → MachineData → SepProp)
    (base : α → BitVec 64) (len : α → Nat) : Contract α where
  pre := fun x t => Own x t ∗ Q x t
  args := c.args
  acc := c.acc
  post := fun x t s => c.post x t s ∗ RoomBytes (base x) (len x)
  res := c.res
  ends := c.ends

/-- **RO lending with the image kept**: `meets_lend_drop` on `core_frame_img`. -/
theorem meets_lend_img [XHost] {α : Type} {c : Contract α} {d : Nat} {entry : Int64}
    (hc : c.Meets d entry)
    (Own Lent Q : α → MachineData → SepProp) (base : α → BitVec 64) (len : α → Nat)
    (hlend : ∀ x t, Lends (Own x t) (Lent x t))
    (hreg : ∀ x t, Own x t ⊢ RoomBytes (base x) (len x))
    (hpre : ∀ x t, Lent x t ∗ Q x t ⊢ c.pre x t) :
    (lendImgC c Own Q base len).Meets d entry := by
  intro x R ra t hcall hargs hacc hstk
  obtain ⟨hstart, hback⟩ :=
    core_frame_img (Own := Own x t.noMem) (Lent := Lent x t.noMem) (Q := Q x t.noMem) (R := R)
      (hlend x t.noMem) (hreg x t.noMem)
  obtain ⟨hal, hdf, hm⟩ := hcall
  have hcall' : Kraken.X64.SysV.Call d
      (Satisfies (c.pre x t.noMem ∗ lendFrameImg (base x) (len x) R)) ra t := by
    refine ⟨hal, hdf, ?_⟩
    refine Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => Std.ExtHashMap.sep_mono (fun _ h => h)
      (fun m0 h0 => ?_) h) hm
    exact Satisfies.mono (sepConj_mono_left (hpre x t.noMem)) (hstart m0 h0)
  refine eventually_weaken _ _ _ _ (fun st hout => ?_)
    (hc x (lendFrameImg (base x) (len x) R) ra t hcall' hargs hacc hstk)
  rcases hout with ⟨hpc, ⟨hrsp, hdf', hsaved, hmem⟩, hkept, hres⟩ | ⟨hends, hend⟩
  · refine Or.inl ⟨hpc, ⟨hrsp, hdf', hsaved, ?_⟩, hkept, hres⟩
    refine Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => Std.ExtHashMap.sep_mono (fun _ h => h)
      (fun m h1 => ?_) h) hmem
    have h2 := hback m _ h1
    rwa [← sepConj_assoc] at h2
  · exact Or.inr ⟨hends, Satisfies.drop_mid (hback _ _ hend)⟩

/-! ## The KEY at known addresses -/

section Key

variable [XHost]

/-- The facts of a KEY written by `ib_nest_cont` at `A` (`keyPart_keyOwn`'s hypotheses). -/
def KeyWOK (A : BitVec 64) (k : NestKey) (nPc : Nat) : Prop :=
  k.cname < 2 ^ 32 ∧ k.lvls < 2 ^ 32 ∧ nPc < 2 ^ 32 ∧ k.ds.length = nPc ∧ (∀ y ∈ k.ds, y < 2 ^ 32) ∧
    RdOK A 24 ∧ RdOK (A + 24#64) (4 * nPc)

/-- **The KEY as `ib_nest_cont` writes it**: the three head words, the second the address `A + 24` of the
`ds` array, and that array, all WRITABLE. -/
def KeyW (A : BitVec 64) (k : NestKey) (nPc : Nat) : SepProp :=
  ⌜KeyWOK A k nPc⌝ ∗
    ((A ↦₆₄* [ConLecheX86.Prove.Store.pack k.cname k.lvls, A + 24#64, ConLecheX86.Prove.Store.pack nPc nPc]) ∗
      X86WP.Heap.pointsToWords32 (A + 24#64) (k.ds.map (BitVec.ofNat 32)))

theorem keyW_keyOwn (A : BitVec 64) (k : NestKey) (nPc : Nat) : KeyW A k nPc ⊢ KeyOwn A k nPc := by
  unfold KeyW
  refine Entails.pure_left fun h => ?_
  obtain ⟨hn, hus, hnPc, hlen, hds, hrd, hrdd⟩ := h
  exact keyPart_keyOwn A k.cname k.lvls nPc k.ds hn hus hnPc hlen hds hrd hrdd

/-- The written KEY is lent as `KeyPRO`. -/
theorem lends_KeyW (A : BitVec 64) (k : NestKey) (nPc : Nat) : Lends (KeyW A k nPc) (KeyPRO A k nPc) :=
  fun h hh => lends_KeyOwn A k nPc h (keyW_keyOwn A k nPc h hh)

/-- The written KEY's heaps are the room bytes `[A, A + 24 + 4 nPc)`. -/
theorem keyW_room (A : BitVec 64) (k : NestKey) (nPc : Nat) : KeyW A k nPc ⊢ RoomBytes A (24 + 4 * nPc) := by
  unfold KeyW
  refine Entails.pure_left fun h => ?_
  obtain ⟨-, -, hnPc, hlen, -⟩ := h
  refine entails_trans ?_ (memRegion_entails_roomBytes _ _)
  rw [memRegion_split A 24 (4 * nPc) (by omega)]
  refine sepConj_mono (Cells233.words64_region _ A (by simp)) ?_
  have h32 := Cells233.words32_region (k.ds.map (BitVec.ofNat 32)) (A + 24#64)
    (by rw [List.length_map, hlen]; omega)
  rw [List.length_map, hlen] at h32
  exact h32

end Key

end ConLecheX86.Prove.F11.Nest
