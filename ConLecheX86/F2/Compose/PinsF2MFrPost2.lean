import ConLecheX86.F2.Prove.F10.HoistRoomC16
import ConLecheX86.F2.Compose.PinsF2MKeep

open Kraken.X64

open Kraken.X64.Parser X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Prove.F9.ClCheck (Wof)
open ConLecheX86.Prove.F9.Top (FrontOutE FrontGhost)

open ConLecheX86.F2.Entries (RegionCell SupportedIn)
open ConLecheX86.F2.Walk.Support (Supp)

namespace ConLecheX86.F2.Compose.PinsM.Keep

/-- Five words of `KeepCells` that travel in `fr_main`'s frame. -/
def KeepW (a : CallArgs) : SepProp :=
  ((Wof a + 1216#64) ↦₆₄ ConLecheX86.F2.Prove.F9.ClCheck.ELM.top a) ∗
    ((Wof a + 2144#64) ↦₆₄ ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) ∗
    (∃∗ v : BitVec 64, (Wof a + 4088#64) ↦₆₄ v) ∗ ((Wof a + 512#64) ↦₆₄ Wof a) ∗
    ((Wof a + 1208#64) ↦₆₄ BitVec.ofNat 64 (ConLecheX86.Prove.F9.ClCheck.Lof a))

/-- What of `KeepCells` travels in `fr_main`'s frame: the five words, and the copy's place with the word 0 behind it. -/
def KeepR (a : CallArgs) : SepProp := KeepW a ∗ ConLecheX86.F2.Compose.Again0 (Wof a)

/-- `KeepCells` is `KeepR` with the two `Fixed` words. -/
theorem keep_split (a : CallArgs) :
    KeepR a ∗ (((Wof a + 1408#64) ↦₆₄ a.inp) ∗ ((Wof a + 520#64) ↦₆₄ BitVec.ofNat 64 a.b.size)) =
      ConLecheX86.F2.Compose.C.KeepCells a (ConLecheX86.F2.Prove.F9.ClCheck.ELM.top a)
        (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) := by
  unfold KeepR KeepW ConLecheX86.F2.Compose.C.KeepCells
  ac_rfl

/-- The call's region less the sixteen bytes of the two `Fixed` words of `KeepCells`. -/
def RgK [Host] (code ro : Program) (k0 k1 : Nat) (a : CallArgs) (x : BitVec 64) (c : HeapCell) : Prop :=
  RegionCell code ro k0 k1 a x c ∧ 8 ≤ (x - (Wof a + 1408#64)).toNat ∧ 8 ≤ (x - (Wof a + 520#64)).toNat

/-- The heap of a 64-bit points-to has no cell eight bytes or more past its address. -/
theorem bytes8_none (p v x : BitVec 64) (h : 8 ≤ (x - p).toNat) :
    ((Heap.bytesK .rw p [v.extractLsb' 0 8, v.extractLsb' 8 8, v.extractLsb' 16 8,
      v.extractLsb' 24 8, v.extractLsb' 32 8, v.extractLsb' 40 8, v.extractLsb' 48 8,
      v.extractLsb' 56 8]).phys x) = none := by
  simp only [Heap.bytesK]
  split
  · rename_i hc
    have hl : (x - p).toNat < 8 := hc
    lia
  · rfl

/-- A cell of that heap is within eight bytes of the address. -/
theorem bytes8_some (p v x : BitVec 64)
    (h : ((Heap.bytesK .rw p [v.extractLsb' 0 8, v.extractLsb' 8 8, v.extractLsb' 16 8,
      v.extractLsb' 24 8, v.extractLsb' 32 8, v.extractLsb' 40 8, v.extractLsb' 48 8,
      v.extractLsb' 56 8]).phys x).isSome) : (x - p).toNat < 8 := by
  rcases Nat.lt_or_ge (x - p).toNat 8 with hc | hc
  · exact hc
  · rw [bytes8_none p v x hc] at h
    simp at h

/-- Two words sixteen bytes or more apart: the first avoids the second's heap. -/
theorem avoid_pt64_pt64 (p q v w : BitVec 64) (hpq : ∀ x : BitVec 64, (x - q).toNat < 8 → 8 ≤ (x - p).toNat) :
    AvoidK (p ↦₆₄ v) (Heap.bytesK .rw q [w.extractLsb' 0 8, w.extractLsb' 8 8, w.extractLsb' 16 8,
      w.extractLsb' 24 8, w.extractLsb' 32 8, w.extractLsb' 40 8, w.extractLsb' 48 8, w.extractLsb' 56 8]) := by
  intro h hh x hx
  rw [((exact_pt64 p v).1 h).1 hh]
  exact bytes8_none p v x (hpq x (bytes8_some q w x hx))

/-- `P ⊢ P ∗ anyHeap`. -/
theorem self_any (P : SepProp) : P ⊢ P ∗ anyHeap := by
  refine entails_trans (fun h hp => ?_) (Entails.of_eq (sepConj_comm anyHeap P))
  exact ⟨Heap.empty, h, ⟨fun _ => Or.inl rfl, fun _ => Or.inl rfl⟩, by apply Heap.ext <;> funext x <;> rfl,
    trivial, hp⟩

section Fixed

variable [XHost]

/-- `fr_main`'s post holds the input word `S + 1408` of `Fixed`. -/
theorem post_fixed1 {T : ConLecheX86.F2.Prove.F10.BiInit.BiTabs} {F : ConLecheX86.F2.Prove.F1.PgView.RestFam}
    {room : ConLecheX86.Model.Parse.Room} {H : ConLecheX86.F2.Prove.F10.Prep.HoistSpec} {preB : List (BitVec 8)}
    {HK : H.Img → H.Img → Prop} (D : Nat) (x : ConLecheX86.F2.Prove.F10.FrMainC16.Args T F H) (lo : BitVec 64)
    (e e' : MachineData) (Fr : SepProp) (S v : BitVec 64) (hS : e.regs.r14.toBitVec = S) (hv : x.inA = v) :
    (ConLecheX86.Compose.Bridge.withArea
        (ConLecheX86.F2.Prove.F10.FrMainC16.Twin.frMainCT T F room H preB HK) D).post (x, lo) e e' ∗ Fr ⊢
      ((S + 1408#64) ↦₆₄ v) ∗ anyHeap := by
  subst hS hv
  refine sep_any_left ?_
  show (ConLecheX86.F2.Prove.F10.FrMainC16.Twin.frMainCT T F room H preB HK).post x e e' ∗
    ConLecheX86.Prove.F9.Decl.StackCells lo e ⊢ _
  refine sep_any_left ?_
  rw [ConLecheX86.F2.Compose.Supply.PostFactsT.frMainCT_post_eq]
  refine sepExists_elim fun g => sep_any_right ?_
  unfold ConLecheX86.F2.Compose.FrPost.PostJ.postCellsJ
  refine sep_any_right (sep_any_right (sep_any_left ?_))
  unfold ConLecheX86.F2.Prove.F10.FrMainC16.Fixed
  exact sep_any_right (sep_any_right (sep_any_right (sep_any_right (sep_any_right (sep_any_right
    (sep_any_right (sep_any_left (self_any _))))))))

/-- `fr_main`'s post holds the input length word `S + 520` of `Fixed`. -/
theorem post_fixed2 {T : ConLecheX86.F2.Prove.F10.BiInit.BiTabs} {F : ConLecheX86.F2.Prove.F1.PgView.RestFam}
    {room : ConLecheX86.Model.Parse.Room} {H : ConLecheX86.F2.Prove.F10.Prep.HoistSpec} {preB : List (BitVec 8)}
    {HK : H.Img → H.Img → Prop} (D : Nat) (x : ConLecheX86.F2.Prove.F10.FrMainC16.Args T F H) (lo : BitVec 64)
    (e e' : MachineData) (Fr : SepProp) (S : BitVec 64) (n : Nat) (hS : e.regs.r14.toBitVec = S)
    (hn : x.inB.length = n) :
    (ConLecheX86.Compose.Bridge.withArea
        (ConLecheX86.F2.Prove.F10.FrMainC16.Twin.frMainCT T F room H preB HK) D).post (x, lo) e e' ∗ Fr ⊢
      ((S + 520#64) ↦₆₄ BitVec.ofNat 64 n) ∗ anyHeap := by
  subst hS hn
  refine sep_any_left ?_
  show (ConLecheX86.F2.Prove.F10.FrMainC16.Twin.frMainCT T F room H preB HK).post x e e' ∗
    ConLecheX86.Prove.F9.Decl.StackCells lo e ⊢ _
  refine sep_any_left ?_
  rw [ConLecheX86.F2.Compose.Supply.PostFactsT.frMainCT_post_eq]
  refine sepExists_elim fun g => sep_any_right ?_
  unfold ConLecheX86.F2.Compose.FrPost.PostJ.postCellsJ
  refine sep_any_right (sep_any_right (sep_any_left ?_))
  unfold ConLecheX86.F2.Prove.F10.FrMainC16.Fixed
  exact sep_any_right (sep_any_right (sep_any_right (sep_any_right (sep_any_right (sep_any_right
    (sep_any_right (sep_any_right (sep_any_left (self_any _)))))))))

end Fixed

/-- The words at `S + 1408` and `S + 520` are apart. -/
theorem apart_1408_520 (S : BitVec 64) :
    ∀ x : BitVec 64, (x - (S + 520#64)).toNat < 8 → 8 ≤ (x - (S + 1408#64)).toNat := by
  intro x hx
  ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

/-- The read-write cells apart from the two `Fixed` words; a read-only cell is not constrained (a read-only cell
can never sit where a word of `KeepCells` sits in the same heap: the two cells would differ). -/
def RwApart (a : CallArgs) (x : BitVec 64) : HeapCell → Prop
  | .rw _ => 8 ≤ (x - (Wof a + 1408#64)).toNat ∧ 8 ≤ (x - (Wof a + 520#64)).toNat
  | .ro _ => True

/-- The call's region whose read-write cells leave out the sixteen bytes of the two `Fixed` words. -/
def RgKw [Host] (code ro : Program) (k0 k1 : Nat) (a : CallArgs) (x : BitVec 64) (c : HeapCell) : Prop :=
  RegionCell code ro k0 k1 a x c ∧ RwApart a x c

/-- `RgK` is inside `RgKw`. -/
theorem rgKw_of_rgK [Host] {code ro : Program} {k0 k1 : Nat} {a : CallArgs} :
    ∀ x c, RgK code ro k0 k1 a x c → RgKw code ro k0 k1 a x c := by
  intro x c h
  refine ⟨h.1, ?_⟩
  cases c with
  | rw b => exact ⟨h.2.1, h.2.2⟩
  | ro b => trivial

/-- Support in a smaller region is support in a larger one. -/
theorem supp_weakenQ {Q Q' : BitVec 64 → HeapCell → Prop} {P : SepProp} (hQ : ∀ x c, Q x c → Q' x c)
    (hs : Supp Q P) : Supp Q' P :=
  fun h hp => ⟨fun x c hc => hQ x c ((hs h hp).1 x c hc), (hs h hp).2⟩

/-- No heap of `Q` has, at an address, the very cell `k` has there. -/
def AvoidC (Q : SepProp) (k : Heap) : Prop :=
  ∀ h, Q.holds h → ∀ x c, h.phys x = some c → k.phys x = some c → False

/-- `AvoidK` gives `AvoidC`. -/
theorem avoidC_of_avoidK {Q : SepProp} {k : Heap} (hav : AvoidK Q k) : AvoidC Q k := by
  intro h hq x c h1 h2
  rw [hav h hq x (by rw [h2]; rfl)] at h1
  cases h1

/-- Two parts that each avoid `k`'s cells avoid them together. -/
theorem avoidC_sepConj {A B : SepProp} {k : Heap} (hA : AvoidC A k) (hB : AvoidC B k) : AvoidC (A ∗ B) k := by
  rintro _ ⟨g1, g2, -, rfl, h1, h2⟩ x c hx hk
  change (g1.phys x).or (g2.phys x) = some c at hx
  cases e : g1.phys x with
  | some c' =>
    rw [e] at hx
    have hcc : c' = c := by simpa using hx
    subst hcc
    exact hA g1 h1 x c' e hk
  | none =>
    rw [e] at hx
    exact hB g2 h2 x c (by simpa using hx) hk

/-- A part supported in a region none of whose cells is `k`'s cell avoids `k`. -/
theorem avoidC_of_supportedIn {Q : BitVec 64 → HeapCell → Prop} {P : SepProp} {k : Heap}
    (hq : ∀ x c, Q x c → k.phys x = some c → False) : AvoidC (SupportedIn Q P) k :=
  fun _ hh x c hx hk => hq x c (hh.2.1 x c hx) hk

/-- **Taking an exact part back from `anyHeap`, with `AvoidC`**. -/
theorem extract_exactC {P Q K : SepProp} {k : Heap} (hk : ExactK K k) (hav : AvoidC Q k)
    (h1 : P ⊢ Q ∗ anyHeap) (h2 : P ⊢ K ∗ anyHeap) : P ⊢ Q ∗ (K ∗ anyHeap) := by
  intro h hp
  obtain ⟨hq, hr, hd, rfl, hQ, -⟩ := h1 h hp
  obtain ⟨k', h3, -, he, hK, -⟩ := h2 _ hp
  have hkk : k' = k := (hk.1 k').1 hK
  rw [hkk] at he
  have hphys : ∀ x c, k.phys x = some c → hr.phys x = some c := by
    intro x c hc
    have hx : (hq.phys x).or (hr.phys x) = (k.phys x).or (h3.phys x) :=
      congrArg (fun hh : Heap => hh.phys x) he
    rw [hc] at hx
    cases e : hq.phys x with
    | some c' =>
      rw [e] at hx
      have hcc : c' = c := by simpa using hx
      subst hcc
      exact (hav hq hQ x c' e hc).elim
    | none =>
      rw [e] at hx
      simpa using hx
  refine ⟨hq, hr, hd, rfl, hQ, k,
    { phys := fun x => if (k.phys x).isSome then none else hr.phys x, mapped := hr.mapped },
    ⟨fun x => ?_, fun x => Or.inl (hk.2 x)⟩, ?_, (hk.1 k).2 rfl, trivial⟩
  · unfold Heap.CellDisjoint
    cases e : k.phys x with
    | none => exact Or.inl rfl
    | some c => exact Or.inr (Or.inl (by simp [e]))
  · apply Heap.ext
    · funext x
      show hr.phys x = (k.phys x).or (if (k.phys x).isSome then none else hr.phys x)
      cases e : k.phys x with
      | none => simp
      | some c => simp [hphys x c e]
    · funext x
      show hr.mapped x = (k.mapped x || hr.mapped x)
      rw [hk.2 x]; rfl

/-- A read-write bytes heap holds no read-only cell. -/
theorem bytesK_rw_ne_ro (p : BitVec 64) (bs : List (BitVec 8)) (x : BitVec 64) (b : BitVec 8) :
    (Heap.bytesK .rw p bs).phys x = some (.ro b) → False := by
  simp only [Heap.bytesK]
  split <;> simp

/-- A part supported in `RgKw` avoids the word at `S + 1408`. -/
theorem avoid_rgKw1 [Host] {code ro : Program} {k0 k1 : Nat} {a : CallArgs} {P : SepProp} (v : BitVec 64) :
    AvoidC (SupportedIn (RgKw code ro k0 k1 a) P) (Heap.bytesK .rw (Wof a + 1408#64) [v.extractLsb' 0 8,
      v.extractLsb' 8 8, v.extractLsb' 16 8, v.extractLsb' 24 8, v.extractLsb' 32 8, v.extractLsb' 40 8,
      v.extractLsb' 48 8, v.extractLsb' 56 8]) :=
  avoidC_of_supportedIn (fun x c h hk => by
    cases c with
    | rw b =>
      have h2 : 8 ≤ (x - (Wof a + 1408#64)).toNat ∧ 8 ≤ (x - (Wof a + 520#64)).toNat := h.2
      rw [bytes8_none _ v x h2.1] at hk
      cases hk
    | ro b => exact bytesK_rw_ne_ro _ _ x b hk)

/-- A part supported in `RgKw` avoids the word at `S + 520`. -/
theorem avoid_rgKw2 [Host] {code ro : Program} {k0 k1 : Nat} {a : CallArgs} {P : SepProp} (v : BitVec 64) :
    AvoidC (SupportedIn (RgKw code ro k0 k1 a) P) (Heap.bytesK .rw (Wof a + 520#64) [v.extractLsb' 0 8,
      v.extractLsb' 8 8, v.extractLsb' 16 8, v.extractLsb' 24 8, v.extractLsb' 32 8, v.extractLsb' 40 8,
      v.extractLsb' 48 8, v.extractLsb' 56 8]) :=
  avoidC_of_supportedIn (fun x c h hk => by
    cases c with
    | rw b =>
      have h2 : 8 ≤ (x - (Wof a + 1408#64)).toNat ∧ 8 ≤ (x - (Wof a + 520#64)).toNat := h.2
      rw [bytes8_none _ v x h2.2] at hk
      cases hk
    | ro b => exact bytesK_rw_ne_ro _ _ x b hk)

end ConLecheX86.F2.Compose.PinsM.Keep
