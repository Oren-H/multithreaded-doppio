import ConLecheX86.Isa.OutKeep
import ConLecheX86.F2.Entries.BridgeProof
import ConLecheX86.F2.Compose.ValueFamilyM
import ConLecheX86.Hand.F2.Compose.Supply.TopModelM3AtR
import ConLecheX86.F2.Compose.FrPost.FrameJ5
import ConLecheX86.F2.Compose.FrPost.EnvFitEntry

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Check.V2 (InBlock ImageSet)
open ConLecheX86.F2.Entries
open ConLecheX86.F2.Entries.BridgeProof (union_phys_left union_phys_right_of)
open ConLecheX86.Prove.F9.ClCheck (Wof Lof padOf)

namespace ConLecheX86.F2.Compose.HostT

/-! ## 1. Access facts from where the addresses lie -/

section Region
variable [Host] {code ro : Program} {k0 k1 : Nat} {a : CallArgs}

/-- **`RdOK` from the place of the bytes**: at a host of the fold's shape, the bytes of the work region,
the pins and the image are readable. -/
theorem rdOK_of_in {X : XHost} (hX : FoldHostOK X code ro k0 k1 a) {p : BitVec 64} {n : Nat}
    (hin : ∀ j, j < n → InBlock a.work a.wlen ((p.toNat + j) % 2 ^ 64) ∨
      InBlock a.pins a.pb.size ((p.toNat + j) % 2 ^ 64) ∨ ImageSet code ro k0 k1 ((p.toNat + j) % 2 ^ 64)) :
    @RdOK X p n := by
  intro j hj
  rcases hin j hj with ⟨i, hi, hx⟩ | ⟨i, hi, hx⟩ | hI
  · rw [hx]; exact hX.2.2.1 i hi
  · rw [hx]; exact hX.2.1 i hi
  · exact hX.2.2.2.2 _ hI

/-- **`WrOK` from the place of the bytes**: at a host of the fold's shape, the work region is writable. -/
theorem wrOK_of_in {X : XHost} (hX : FoldHostOK X code ro k0 k1 a) {p : BitVec 64} {n : Nat}
    (hin : ∀ j, j < n → InBlock a.work a.wlen ((p.toNat + j) % 2 ^ 64)) : @WrOK X p n := by
  intro j hj
  obtain ⟨i, hi, hx⟩ := hin j hj
  rw [hx]; exact hX.2.2.2.1 i hi

omit [Host] in
theorem inBlock_wof (a : CallArgs) {j : Nat} (hj : j < Lof a) :
    InBlock a.work a.wlen (((Wof a).toNat + j) % 2 ^ 64) := by
  refine ⟨(padOf a.work).toNat + j, by simp only [Lof] at hj; omega, ?_⟩
  simp only [Wof]
  rw [BitVec.toNat_add, Nat.mod_add_mod, Nat.add_assoc]

/-- **`WrOK (Wof a) n` at every host of the fold's shape, for `n ≤ Lof a`**: the state block and the map's `WrOK S M.endB` are of this form; each needs its length `≤ Lof a` (a fact of the layout). -/
theorem wrOK_wof {X : XHost} (hX : FoldHostOK X code ro k0 k1 a) {n : Nat} (hn : n ≤ Lof a) :
    @WrOK X (Wof a) n :=
  wrOK_of_in hX fun _ hj => inBlock_wof a (by omega)

/-- The two hosts of the fold's shape have the same program and layout: a fact that reads the host only
through `XHost.toHost` (the labels of the image: `PinTabs`, `clsAddr`) reads the same at both. -/
theorem toHost_eq {X1 X2 : XHost} (hX1 : FoldHostOK X1 code ro k0 k1 a)
    (hX2 : FoldHostOK X2 code ro k0 k1 a) : X1.toHost = X2.toHost :=
  hX1.1.trans hX2.1.symm

end Region

/-! ## 2. Access facts from the cells of a supported heap -/

/-- The address `p + j`, as the heap names it, is the byte `(p.toNat + j) % 2^64` that `RdOK`/`WrOK` name. -/
theorem toNat_add_ofNat (p : BitVec 64) (j : Nat) :
    (p + BitVec.ofNat 64 j).toNat = (p.toNat + j) % 2 ^ 64 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod]

section Cells
variable [Host] {code ro : Program} {k0 k1 : Nat} {a : CallArgs}

/-- **`RdOK` from the cells of a supported heap**: a supported heap that holds a cell at every byte of
`[p, p + n)` puts those bytes in the work region, the pins or the image, which every host of the fold's shape
reads. -/
theorem rdOK_of_cells {X : XHost} (hX : FoldHostOK X code ro k0 k1 a) {h : Heap}
    (hs : ∀ x c, h.phys x = some c → RegionCell code ro k0 k1 a x c) {p : BitVec 64} {n : Nat}
    (hc : ∀ j, j < n → ∃ c, h.phys (p + BitVec.ofNat 64 j) = some c) : @RdOK X p n := by
  apply rdOK_of_in hX
  intro j hj
  obtain ⟨c, hcj⟩ := hc j hj
  have hr := hs _ c hcj
  cases c with
  | rw b =>
    have h' : InBlock a.work a.wlen (p + BitVec.ofNat 64 j).toNat := hr
    rw [toNat_add_ofNat] at h'
    exact Or.inl h'
  | ro b =>
    have h' : InBlock a.pins a.pb.size (p + BitVec.ofNat 64 j).toNat ∨
        ImageSet code ro k0 k1 (p + BitVec.ofNat 64 j).toNat := hr
    rw [toNat_add_ofNat] at h'
    exact Or.inr h'

/-- **`WrOK` from the read-write cells of a supported heap**: a supported read-write cell lies in the
work region. -/
theorem wrOK_of_cells {X : XHost} (hX : FoldHostOK X code ro k0 k1 a) {h : Heap}
    (hs : ∀ x c, h.phys x = some c → RegionCell code ro k0 k1 a x c) {p : BitVec 64} {n : Nat}
    (hc : ∀ j, j < n → ∃ b, h.phys (p + BitVec.ofNat 64 j) = some (.rw b)) : @WrOK X p n := by
  apply wrOK_of_in hX
  intro j hj
  obtain ⟨b, hb⟩ := hc j hj
  have h' : InBlock a.work a.wlen (p + BitVec.ofNat 64 j).toNat := hs _ _ hb
  rwa [toNat_add_ofNat] at h'

end Cells

/-! ### A host that writes a part of the work region -/

/-- **The fold's host with a part of its writable bytes**: `FoldHostOK` with the bytes of the work region writable where `Q` says so. -/
def FoldHostQ [h : Host] (X : XHost) (Q : Nat → Prop) (code ro : Program) (k0 k1 : Nat) (a : CallArgs) : Prop :=
  X.toHost = h ∧ @RdOK X a.pins a.pb.size ∧ @RdOK X a.work a.wlen ∧ (∀ x, InBlock a.work a.wlen x → Q x → X.wr x) ∧ ∀ x, ImageSet code ro k0 k1 x → X.rd x

section Part
variable [Host] {code ro : Program} {k0 k1 : Nat} {a : CallArgs} {Q : Nat → Prop}

/-- The whole host writes every part. -/
theorem _root_.ConLecheX86.F2.Entries.FoldHostOK.part {X : XHost} (hX : FoldHostOK X code ro k0 k1 a) : FoldHostQ X Q code ro k0 k1 a :=
  ⟨hX.1, hX.2.1, hX.2.2.1, fun x hx _ => by obtain ⟨i, hi, e⟩ := hx; rw [e]; exact hX.2.2.2.1 i hi, hX.2.2.2.2⟩

/-- **The host narrowed by `Q` writes the part `Q`.** -/
theorem _root_.ConLecheX86.F2.Entries.FoldHostOK.narrow {X : XHost} (hX : FoldHostOK X code ro k0 k1 a) : FoldHostQ (X.narrow Q) Q code ro k0 k1 a :=
  ⟨hX.1, hX.2.1, hX.2.2.1, fun x hx hq => by obtain ⟨i, hi, e⟩ := hx; exact ⟨by rw [e]; exact hX.2.2.2.1 i hi, hq⟩, hX.2.2.2.2⟩

theorem toHost_eqQ {X1 X2 : XHost} (hX1 : FoldHostOK X1 code ro k0 k1 a) (hX2 : FoldHostQ X2 Q code ro k0 k1 a) : X1.toHost = X2.toHost := hX1.1.trans hX2.1.symm

theorem rdOK_of_inQ {X : XHost} (hX : FoldHostQ X Q code ro k0 k1 a) {p : BitVec 64} {n : Nat}
    (hin : ∀ j, j < n → InBlock a.work a.wlen ((p.toNat + j) % 2 ^ 64) ∨ InBlock a.pins a.pb.size ((p.toNat + j) % 2 ^ 64) ∨ ImageSet code ro k0 k1 ((p.toNat + j) % 2 ^ 64)) : @RdOK X p n := by
  intro j hj
  rcases hin j hj with ⟨i, hi, hx⟩ | ⟨i, hi, hx⟩ | hI
  · rw [hx]; exact hX.2.2.1 i hi
  · rw [hx]; exact hX.2.1 i hi
  · exact hX.2.2.2.2 _ hI

theorem wrOK_of_inQ {X : XHost} (hX : FoldHostQ X Q code ro k0 k1 a) {p : BitVec 64} {n : Nat}
    (hin : ∀ j, j < n → InBlock a.work a.wlen ((p.toNat + j) % 2 ^ 64)) (hq : ∀ j, j < n → Q ((p.toNat + j) % 2 ^ 64)) : @WrOK X p n :=
  fun j hj => hX.2.2.2.1 _ (hin j hj) (hq j hj)

theorem rdOK_of_cellsQ {X : XHost} (hX : FoldHostQ X Q code ro k0 k1 a) {h : Heap} (hs : ∀ x c, h.phys x = some c → RegionCell code ro k0 k1 a x c) {p : BitVec 64} {n : Nat}
    (hc : ∀ j, j < n → ∃ c, h.phys (p + BitVec.ofNat 64 j) = some c) : @RdOK X p n := by
  apply rdOK_of_inQ hX
  intro j hj
  obtain ⟨c, hcj⟩ := hc j hj
  have hr := hs _ c hcj
  cases c with
  | rw b =>
    have h' : InBlock a.work a.wlen (p + BitVec.ofNat 64 j).toNat := hr
    rw [toNat_add_ofNat] at h'
    exact Or.inl h'
  | ro b =>
    have h' : InBlock a.pins a.pb.size (p + BitVec.ofNat 64 j).toNat ∨ ImageSet code ro k0 k1 (p + BitVec.ofNat 64 j).toNat := hr
    rw [toNat_add_ofNat] at h'
    exact Or.inr h'

/-- **`WrOK` from the read-write cells of a supported heap whose cells lie in the part.** -/
theorem wrOK_of_cellsQ {X : XHost} (hX : FoldHostQ X Q code ro k0 k1 a) {h : Heap} (hs : ∀ x c, h.phys x = some c → RegionCell code ro k0 k1 a x c)
    (hq : ∀ x c, h.phys x = some c → Q x.toNat) {p : BitVec 64} {n : Nat} (hc : ∀ j, j < n → ∃ b, h.phys (p + BitVec.ofNat 64 j) = some (.rw b)) : @WrOK X p n := by
  apply wrOK_of_inQ hX
  · intro j hj
    obtain ⟨b, hb⟩ := hc j hj
    have h' : InBlock a.work a.wlen (p + BitVec.ofNat 64 j).toNat := hs _ _ hb
    rwa [toNat_add_ofNat] at h'
  · intro j hj
    obtain ⟨b, hb⟩ := hc j hj
    have h' := hq _ _ hb
    rwa [toNat_add_ofNat] at h'

end Part

/-! ### Which bytes an assertion holds as read-write cells -/

/-- Every heap of `P` holds a read-write cell at `p + j` for every `j` in `T`. -/
def CoversAt (P : SepProp) (p : BitVec 64) (T : Nat → Prop) : Prop :=
  ∀ h, P.holds h → ∀ j, T j → ∃ b, h.phys (p + BitVec.ofNat 64 j) = some (.rw b)

theorem coversAt_mono {P : SepProp} {p : BitVec 64} {T T' : Nat → Prop} (hT : ∀ j, T' j → T j)
    (h : CoversAt P p T) : CoversAt P p T' :=
  fun hh hp j hj => h hh hp j (hT j hj)

/-- One byte. -/
theorem coversAt_pointsTo8 {q p : BitVec 64} {k : Nat} (hq : q = p + BitVec.ofNat 64 k) (v : BitVec 8) :
    CoversAt (q ↦₈ v) p (· = k) := by
  rintro _ rfl j rfl
  exact ⟨v, by rw [← hq]; simp [Heap.singleton]⟩

/-- Both sides of a separating conjunction. -/
theorem coversAt_sep {P R : SepProp} {p : BitVec 64} {T U : Nat → Prop} (hP : CoversAt P p T)
    (hR : CoversAt R p U) : CoversAt (P ∗ R) p (fun j => T j ∨ U j) := by
  rintro _ ⟨h1, h2, hd, rfl, h1P, h2R⟩ j (hj | hj)
  · obtain ⟨b, hb⟩ := hP h1 h1P j hj
    exact ⟨b, union_phys_left hb⟩
  · obtain ⟨b, hb⟩ := hR h2 h2R j hj
    exact ⟨b, union_phys_right_of hd hb⟩

theorem coversAt_sep_left {P R : SepProp} {p : BitVec 64} {T : Nat → Prop} (hP : CoversAt P p T) :
    CoversAt (P ∗ R) p T := by
  rintro _ ⟨h1, h2, hd, rfl, h1P, -⟩ j hj
  obtain ⟨b, hb⟩ := hP h1 h1P j hj
  exact ⟨b, union_phys_left hb⟩

theorem coversAt_sep_right {P R : SepProp} {p : BitVec 64} {U : Nat → Prop} (hR : CoversAt R p U) :
    CoversAt (P ∗ R) p U := by
  rintro _ ⟨h1, h2, hd, rfl, -, h2R⟩ j hj
  obtain ⟨b, hb⟩ := hR h2 h2R j hj
  exact ⟨b, union_phys_right_of hd hb⟩

theorem add_ofNat_assoc (p : BitVec 64) (k i : Nat) :
    p + BitVec.ofNat 64 k + BitVec.ofNat 64 i = p + BitVec.ofNat 64 (k + i) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- A 32-bit cell at `p + k`: the four bytes `k .. k + 3`. -/
theorem coversAt_pointsTo32 (p : BitVec 64) (k : Nat) (v : BitVec 32) :
    CoversAt ((p + BitVec.ofNat 64 k) ↦₃₂ v) p (fun j => k ≤ j ∧ j < k + 4) := by
  have h := coversAt_sep (coversAt_pointsTo8 (add_ofNat_assoc p k 0) (v.extractLsb' 0 8))
    (coversAt_sep (coversAt_pointsTo8 (add_ofNat_assoc p k 1) (v.extractLsb' 8 8))
      (coversAt_sep (coversAt_pointsTo8 (add_ofNat_assoc p k 2) (v.extractLsb' 16 8))
        (coversAt_pointsTo8 (add_ofNat_assoc p k 3) (v.extractLsb' 24 8))))
  refine coversAt_mono ?_ h
  intro j ⟨h1, h2⟩
  omega

/-- The 32-bit cells `vs` at `p + k`: the bytes `k .. k + 4 |vs| - 1`. -/
theorem coversAt_words32 (p : BitVec 64) : ∀ (vs : List (BitVec 32)) (k : Nat),
    CoversAt ((p + BitVec.ofNat 64 k) ↦₃₂* vs) p (fun j => k ≤ j ∧ j < k + 4 * vs.length)
  | [], _ => by
    intro _ _ j ⟨h1, h2⟩
    simp at h2
    omega
  | v :: vs, k => by
    rw [pointsToWords32_cons]
    have e : p + BitVec.ofNat 64 k + 4#64 = p + BitVec.ofNat 64 (k + 4) := add_ofNat_assoc p k 4
    rw [e]
    refine coversAt_mono ?_ (coversAt_sep (coversAt_pointsTo32 p k v) (coversAt_words32 p vs (k + 4)))
    intro j ⟨h1, h2⟩
    simp only [List.length_cons] at h2
    omega

/-- A 64-bit cell at `p + k`: the eight bytes `k .. k + 7`. -/
theorem coversAt_pointsTo64 (p : BitVec 64) (k : Nat) (v : BitVec 64) :
    CoversAt ((p + BitVec.ofNat 64 k) ↦₆₄ v) p (fun j => k ≤ j ∧ j < k + 8) := by
  have h := coversAt_sep (coversAt_pointsTo8 (add_ofNat_assoc p k 0) (v.extractLsb' 0 8))
    (coversAt_sep (coversAt_pointsTo8 (add_ofNat_assoc p k 1) (v.extractLsb' 8 8))
      (coversAt_sep (coversAt_pointsTo8 (add_ofNat_assoc p k 2) (v.extractLsb' 16 8))
        (coversAt_sep (coversAt_pointsTo8 (add_ofNat_assoc p k 3) (v.extractLsb' 24 8))
          (coversAt_sep (coversAt_pointsTo8 (add_ofNat_assoc p k 4) (v.extractLsb' 32 8))
            (coversAt_sep (coversAt_pointsTo8 (add_ofNat_assoc p k 5) (v.extractLsb' 40 8))
              (coversAt_sep (coversAt_pointsTo8 (add_ofNat_assoc p k 6) (v.extractLsb' 48 8))
                (coversAt_pointsTo8 (add_ofNat_assoc p k 7) (v.extractLsb' 56 8))))))))
  refine coversAt_mono ?_ h
  intro j ⟨h1, h2⟩
  omega

/-- The 64-bit cells `ws` at `p + k`: the bytes `k .. k + 8 |ws| - 1`. The DECL / BLOCK words, ENV's four
areas, the arena, INST, T_GEN and the kept areas are of this form. -/
theorem coversAt_words64 (p : BitVec 64) : ∀ (ws : List (BitVec 64)) (k : Nat),
    CoversAt ((p + BitVec.ofNat 64 k) ↦₆₄* ws) p (fun j => k ≤ j ∧ j < k + 8 * ws.length)
  | [], _ => by
    intro _ _ j ⟨h1, h2⟩
    simp at h2
    omega
  | w :: ws, k => by
    have e0 : ((p + BitVec.ofNat 64 k) ↦₆₄* (w :: ws)) =
        (((p + BitVec.ofNat 64 k) ↦₆₄ w) ∗ ((p + BitVec.ofNat 64 k + 8#64) ↦₆₄* ws)) := rfl
    rw [e0]
    have e : p + BitVec.ofNat 64 k + 8#64 = p + BitVec.ofNat 64 (k + 8) := add_ofNat_assoc p k 8
    rw [e]
    refine coversAt_mono ?_ (coversAt_sep (coversAt_pointsTo64 p k w) (coversAt_words64 p ws (k + 8)))
    intro j ⟨h1, h2⟩
    simp only [List.length_cons] at h2
    omega

/-- A block of 64-bit words at `q` covers `[q, q + 8 |ws|)`. -/
theorem coversAt_words64_base (q : BitVec 64) (ws : List (BitVec 64)) :
    CoversAt (q ↦₆₄* ws) q (fun j => j < 8 * ws.length) := by
  have h := coversAt_words64 q ws 0
  have e : q + BitVec.ofNat 64 0 = q := by simp
  rw [e] at h
  exact coversAt_mono (fun j hj => ⟨Nat.zero_le _, by omega⟩) h

/-! ### Which bytes an assertion holds as cells of either kind (read-only blocks) -/

/-- Every heap of `P` holds a cell at `p + j` for every `j` in `T`. -/
def CoversAnyAt (P : SepProp) (p : BitVec 64) (T : Nat → Prop) : Prop :=
  ∀ h, P.holds h → ∀ j, T j → ∃ c, h.phys (p + BitVec.ofNat 64 j) = some c

theorem coversAnyAt_mono {P : SepProp} {p : BitVec 64} {T T' : Nat → Prop} (hT : ∀ j, T' j → T j)
    (h : CoversAnyAt P p T) : CoversAnyAt P p T' :=
  fun hh hp j hj => h hh hp j (hT j hj)

theorem coversAnyAt_sep_left {P R : SepProp} {p : BitVec 64} {T : Nat → Prop} (hP : CoversAnyAt P p T) :
    CoversAnyAt (P ∗ R) p T := by
  rintro _ ⟨h1, h2, hd, rfl, h1P, -⟩ j hj
  obtain ⟨c, hc⟩ := hP h1 h1P j hj
  exact ⟨c, union_phys_left hc⟩

theorem coversAnyAt_sep_right {P R : SepProp} {p : BitVec 64} {U : Nat → Prop} (hR : CoversAnyAt R p U) :
    CoversAnyAt (P ∗ R) p U := by
  rintro _ ⟨h1, h2, hd, rfl, -, h2R⟩ j hj
  obtain ⟨c, hc⟩ := hR h2 h2R j hj
  exact ⟨c, union_phys_right_of hd hc⟩

/-- The read-only bytes `bs` at `p + k`: the bytes `k .. k + |bs| - 1`. The pin buffer
`o.p ↦ᵣ bitsOf buf`, `clsAddr ↦ᵣ clsBytes` and the tables of `PinTabs` are of this form. -/
theorem coversAnyAt_bytesRO (p : BitVec 64) : ∀ (bs : List (BitVec 8)) (k : Nat),
    CoversAnyAt ((p + BitVec.ofNat 64 k) ↦ᵣ bs) p (fun j => k ≤ j ∧ j < k + bs.length)
  | [], _ => by
    intro _ _ j ⟨h1, h2⟩
    simp at h2
    omega
  | b :: bs, k => by
    have e0 : ((p + BitVec.ofNat 64 k) ↦ᵣ (b :: bs)) =
        (((p + BitVec.ofNat 64 k) ↦₈ᵣ b) ∗ ((p + BitVec.ofNat 64 k + 1#64) ↦ᵣ bs)) := rfl
    rw [e0]
    have e : p + BitVec.ofNat 64 k + 1#64 = p + BitVec.ofNat 64 (k + 1) := add_ofNat_assoc p k 1
    rw [e]
    rintro _ ⟨h1, h2, hd, rfl, rfl, h2R⟩ j ⟨hj1, hj2⟩
    simp only [List.length_cons] at hj2
    by_cases hjk : j = k
    · subst hjk
      exact ⟨.ro b, union_phys_left (by simp [Heap.singletonRO])⟩
    · obtain ⟨c, hc⟩ := coversAnyAt_bytesRO p bs (k + 1) h2 h2R j ⟨by omega, by omega⟩
      exact ⟨c, union_phys_right_of hd hc⟩

/-- A read-only block at `q` covers `[q, q + |bs|)`. -/
theorem coversAnyAt_bytesRO_base (q : BitVec 64) (bs : List (BitVec 8)) :
    CoversAnyAt (q ↦ᵣ bs) q (fun j => j < bs.length) := by
  have h := coversAnyAt_bytesRO q bs 0
  have e : q + BitVec.ofNat 64 0 = q := by simp
  rw [e] at h
  exact coversAnyAt_mono (fun j hj => ⟨Nat.zero_le _, by omega⟩) h

/-- **The ORDER cells hold read-write cells at every byte of ORDER's block**. -/
theorem coversAt_orderCells (_S ob : BitVec 64) (os : List (BitVec 32)) :
    CoversAt (ConLecheX86.Prove.F9.Decl.OrderCells _S ob os) ob (fun j => j < 4 * os.length) := by
  have h := coversAt_words32 ob os 0
  have e : ob + BitVec.ofNat 64 0 = ob := by simp
  rw [e] at h
  unfold ConLecheX86.Prove.F9.Decl.OrderCells
  exact coversAt_sep_right (coversAt_sep_right (coversAt_mono (fun j hj => ⟨Nat.zero_le _, by omega⟩) h))

section Order
variable [Host] {code ro : Program} {k0 k1 : Nat} {a : CallArgs}

/-- **`RdOK` of an assertion's read-write block, at every host of the fold's shape**. -/
theorem rdOK_of_coversAt {X : XHost} (hX : FoldHostOK X code ro k0 k1 a) {P : SepProp} {h : Heap}
    (hP : P.holds h) (hs : ∀ x c, h.phys x = some c → RegionCell code ro k0 k1 a x c) {p : BitVec 64} {n : Nat}
    (hc : CoversAt P p (fun j => j < n)) : @RdOK X p n :=
  rdOK_of_cells hX hs fun j hj => by
    obtain ⟨b, hb⟩ := hc h hP j hj
    exact ⟨_, hb⟩

/-- **`WrOK` of an assertion's read-write block, at every host of the fold's shape**. -/
theorem wrOK_of_coversAt {X : XHost} (hX : FoldHostOK X code ro k0 k1 a) {P : SepProp} {h : Heap}
    (hP : P.holds h) (hs : ∀ x c, h.phys x = some c → RegionCell code ro k0 k1 a x c) {p : BitVec 64} {n : Nat}
    (hc : CoversAt P p (fun j => j < n)) : @WrOK X p n :=
  wrOK_of_cells hX hs fun j hj => hc h hP j hj

theorem wrOK_of_coversAtQ {Q : Nat → Prop} {X : XHost} (hX : FoldHostQ X Q code ro k0 k1 a) {P : SepProp} {h : Heap} (hP : P.holds h) (hs : ∀ x c, h.phys x = some c → RegionCell code ro k0 k1 a x c)
    (hq : ∀ x c, h.phys x = some c → Q x.toNat) {p : BitVec 64} {n : Nat} (hc : CoversAt P p (fun j => j < n)) : @WrOK X p n := wrOK_of_cellsQ hX hs hq fun j hj => hc h hP j hj

theorem rdOK_of_coversAnyAtQ {Q : Nat → Prop} {X : XHost} (hX : FoldHostQ X Q code ro k0 k1 a) {P : SepProp} {h : Heap} (hP : P.holds h) (hs : ∀ x c, h.phys x = some c → RegionCell code ro k0 k1 a x c)
    {p : BitVec 64} {n : Nat} (hc : CoversAnyAt P p (fun j => j < n)) : @RdOK X p n := rdOK_of_cellsQ hX hs fun j hj => hc h hP j hj

theorem rdOK_of_coversAtQ {Q : Nat → Prop} {X : XHost} (hX : FoldHostQ X Q code ro k0 k1 a) {P : SepProp} {h : Heap} (hP : P.holds h) (hs : ∀ x c, h.phys x = some c → RegionCell code ro k0 k1 a x c)
    {p : BitVec 64} {n : Nat} (hc : CoversAt P p (fun j => j < n)) : @RdOK X p n := rdOK_of_cellsQ hX hs fun j hj => (hc h hP j hj).imp' _ fun _ h => h

theorem rdOK_orderCells {X : XHost} (hX : FoldHostOK X code ro k0 k1 a) {S ob : BitVec 64}
    {os : List (BitVec 32)} {h : Heap} (hP : (ConLecheX86.Prove.F9.Decl.OrderCells S ob os).holds h)
    (hs : ∀ x c, h.phys x = some c → RegionCell code ro k0 k1 a x c) : @RdOK X ob (4 * os.length) :=
  rdOK_of_coversAt hX hP hs (coversAt_orderCells S ob os)

end Order

/-! ## 3. Transfer through the connectives -/

section Connectives
variable {Q : BitVec 64 → HeapCell → Prop}

theorem supp_union_left {h1 h2 : Heap} (hs : ∀ x c, (h1.union h2).phys x = some c → Q x c) :
    ∀ x c, h1.phys x = some c → Q x c :=
  fun x c hc => hs x c (union_phys_left hc)

theorem supp_union_right {h1 h2 : Heap} (hd : h1.Disjoint h2)
    (hs : ∀ x c, (h1.union h2).phys x = some c → Q x c) : ∀ x c, h2.phys x = some c → Q x c :=
  fun x c hc => hs x c (union_phys_right_of hd hc)

theorem mapped_union_false {h1 h2 : Heap} (hm : ∀ x, (h1.union h2).mapped x = false) :
    (∀ x, h1.mapped x = false) ∧ ∀ x, h2.mapped x = false := by
  refine ⟨fun x => ?_, fun x => ?_⟩ <;>
  · have := hm x
    change (h1.mapped x || h2.mapped x) = false at this
    rw [Bool.or_eq_false_iff] at this
    first | exact this.1 | exact this.2

end Connectives

open ConLecheX86.F2.Compose.ValueM (mapAtOf outerAt)

abbrev L2At (a : CallArgs) : ConLecheX86.Model.Lim2 := (mapAtOf a).M.lim2 a.b.size

noncomputable abbrev OutAt [XHost] (a : CallArgs) : ConLecheX86.F2.Prove.F9.IfaceWhole.Outer (L2At a) :=
  outerAt (L2At a) (mapAtOf a).M (mapAtOf a).Lw

/-- **`DeclAcc` transfers from a supported heap that holds `DeclCells S d`**:
`WrOK S 4096` from the layout (`4096 ≤ Lof a`, which `ElOK a` gives), DECL and BLOCK from their words
`d.db ↦₆₄* d.dw`, `d.bb ↦₆₄* d.bw`, which the supported heap holds as read-write cells of the work region. -/
theorem declAcc_transfer [h : Host] {code ro : Program} {k0 k1 : Nat} {a : CallArgs} (X2 : XHost)
    (hX2 : FoldHostOK X2 code ro k0 k1 a) (h4096 : 4096 ≤ Lof a) {d : ConLecheX86.Prove.F1.Decl.DeclImg}
    {hh : Heap} (hD : (ConLecheX86.Prove.F1.Decl.DeclCells (Wof a) d).holds hh)
    (hs : ∀ x c, hh.phys x = some c → RegionCell code ro k0 k1 a x c) :
    @ConLecheX86.Prove.F1.Decl.DeclRd X2 (Wof a) d := by
  refine @ConLecheX86.Prove.F1.Decl.DeclAcc.rd X2 _ _ ⟨wrOK_wof hX2 h4096, ?_, ?_⟩
  · refine wrOK_of_coversAt hX2 hD hs ?_
    unfold ConLecheX86.Prove.F1.Decl.DeclCells
    exact coversAt_sep_right (coversAt_sep_right (coversAt_sep_right (coversAt_sep_right
      (coversAt_sep_right (coversAt_sep_right (coversAt_sep_left (coversAt_words64_base _ _)))))))
  · refine wrOK_of_coversAt hX2 hD hs ?_
    unfold ConLecheX86.Prove.F1.Decl.DeclCells
    exact coversAt_sep_right (coversAt_sep_right (coversAt_sep_right (coversAt_sep_right
      (coversAt_sep_right (coversAt_sep_right (coversAt_sep_right (coversAt_words64_base _ _)))))))

end ConLecheX86.F2.Compose.HostT
