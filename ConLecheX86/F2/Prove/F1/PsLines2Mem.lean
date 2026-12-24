import ConLecheX86.F2.Prove.F1.PsLines2Cuts

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.Lines (lineStep linesM)
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLecheX86.Prove.F1.PsLines (off)
open ConLecheX86.Prove.F1.Lines (enc)

namespace ConLecheX86.F2.Prove.F1.PsLines2
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1

/-! ## Words of 32 bits and regions -/

theorem word32_surj (bs : List (BitVec 8)) (hl : bs.length = 4) : ∃ v : BitVec 32, bytesW .W32 v = bs := by
  refine ⟨BitVec.ofInt 32 (Int.ofBytes (bs.map UInt8.ofBitVec)), ?_⟩
  have hb := Int.toBytes_bmod_ofBytes 4 (bs.map UInt8.ofBitVec) (by simp [hl])
  simp only [bytesW, Width.bytes, Width.bits, BitVec.toInt_ofInt]
  rw [show (2 : Nat) ^ 32 = 256 ^ 4 by decide, hb]
  simp [List.map_map, Function.comp_def]

theorem region4 (a : BitVec 64) : memRegion a 4 ⊢ ∃∗ v : BitVec 32, a ↦₃₂ v := by
  rw [memRegion_eq_bytes (by decide)]
  rintro h ⟨bs, hb⟩
  dsimp only at hb
  rw [pure_sepConj] at hb
  obtain ⟨v, hv⟩ := word32_surj bs hb.1
  refine ⟨v, ?_⟩
  show (a ↦₃₂ v).holds h
  have e : (a ↦₃₂ v) = (a ↦ₛ bytesW .W32 v) := ptsW_eq .W32 a v
  rw [e, hv]; exact hb.2

theorem pts4 (a : BitVec 64) (v : BitVec 32) : (a ↦₃₂ v) ⊢ memRegion a 4 := by
  have e : (a ↦₃₂ v) = (a ↦ₛ bytesW .W32 v) := ptsW_eq .W32 a v
  rw [e]
  have := pointsToBytes_memRegion a (bytesW .W32 v)
  rwa [bytesW_length] at this

theorem region32 (k : Nat) : ∀ (a : BitVec 64), 4 * k ≤ 2 ^ 64 →
    memRegion a (4 * k) ⊢ ∃∗ ws : List (BitVec 32), ⌜ws.length = k⌝ ∗ X86WP.Heap.pointsToWords32 a ws := by
  induction k with
  | zero =>
    intro a _
    rw [Nat.mul_zero, memRegion_zero]
    exact entails_trans (pure_intro (P := emp) (rfl : ([] : List (BitVec 32)).length = 0))
      (sepExists_intro (P := fun ws => ⌜ws.length = 0⌝ ∗ X86WP.Heap.pointsToWords32 a ws) [])
  | succ k ih =>
    intro a hk
    rw [show 4 * (k + 1) = 4 + 4 * k by omega, memRegion_split a 4 (4 * k) (by omega)]
    refine entails_trans (sepConj_mono (region4 a) (ih (a + BitVec.ofNat 64 4) (by omega))) ?_
    rw [sepExists_sepConj]
    refine sepExists_elim fun v => ?_
    rw [sepConj_sepExists]
    refine sepExists_elim fun ws => ?_
    refine entails_trans ?_ (sepExists_intro (P := fun ws => ⌜ws.length = k + 1⌝ ∗
      X86WP.Heap.pointsToWords32 a ws) (v :: ws))
    rw [sepConj_left_comm]
    refine pure_elim fun hl => ?_
    refine entails_trans ?_ (pure_intro (by simp [hl]))
    exact entails_refl _

theorem words32_reg : ∀ (ws : List (BitVec 32)) (a : BitVec 64), 4 * ws.length ≤ 2 ^ 64 →
    X86WP.Heap.pointsToWords32 a ws ⊢ memRegion a (4 * ws.length) := by
  intro ws
  induction ws with
  | nil => intro a _; rw [X86WP.Heap.pointsToWords32_nil, List.length_nil, Nat.mul_zero, memRegion_zero]; exact entails_refl _
  | cons v ws ih =>
    intro a hk
    rw [X86WP.Heap.pointsToWords32_cons, List.length_cons, show 4 * (ws.length + 1) = 4 + 4 * ws.length by omega,
      memRegion_split a 4 (4 * ws.length) (by simp at hk; omega)]
    exact sepConj_mono (pts4 a v) (ih (a + 4#64) (by simp at hk; omega))

/-! ## An image that was met is not 0 -/

/-- The window at whose end the digits of a hit stand is not 0: so the clauses `r12 ≠ 0 → ..`, `pimg ≠ 0 → ..` of the invariant open. -/
theorem HitN_win_ne {L : List (BitVec 8)} {o n v : Nat} (h : ConLecheX86.Hand.Prove.F1.PsLinesPredict.HitN (L.drop o) n v)
    (ho : 5 ≤ o) (hL : o + 9 ≤ L.length) : win L (o + n - 8) ≠ 0#64 := by
  obtain ⟨h3, h9, hb, -, -⟩ := h
  intro h0
  have hb7 := byteAt_win (L := L) (i := o + n - 8) (k := 7) (by decide) (by omega)
  rw [h0] at hb7
  have e : L[o + n - 8 + 7]'(by omega) = L[o + n - 1]'(by omega) := by congr 1; omega
  rw [e] at hb7
  have hz : L[o + n - 1]'(by omega) = 0#8 := by
    apply BitVec.eq_of_toNat_eq; rw [← hb7]; decide
  have hm : (0 : UInt8) ∈ ConLecheX86.Hand.Prove.F1.PsLinesPredict.digitsN n v := by
    rw [← hb]
    unfold ConLecheX86.Prove.F1.bytesU
    rw [List.mem_map]
    refine ⟨0#8, ?_, rfl⟩
    rw [List.mem_iff_getElem]
    refine ⟨n - 1, by simp; omega, ?_⟩
    rw [List.getElem_take, List.getElem_drop, ← hz]
    congr 1; omega
  have := (ConLeche.Json.isDigit_iff _).2 (ConLecheX86.Hand.Prove.F1.PsLinesPredict.isDigit_of_mem_digitsN hm)
  revert this; decide

/-! ## The reader's own memory -/

/-- The saved words of the reader: 192 bytes from `S + 2424832`. -/
theorem words_split (S : BitVec 64) : memRegion (S + 2424832#64) 192 =
    (memRegion (S + 2424832#64) 8 ∗ memRegion (S + 2424840#64) 8 ∗ memRegion (S + 2424848#64) 4 ∗ memRegion (S + 2424852#64) 4 ∗
      memRegion (S + 2424856#64) 4 ∗ memRegion (S + 2424860#64) 28 ∗ memRegion (S + 2424888#64) 8 ∗ memRegion (S + 2424896#64) 128) := by
  have h (a : BitVec 64) (i j n : Nat) (hn : n = i + j) (hj : n ≤ 1000) : memRegion a n = memRegion a i ∗ memRegion (a + BitVec.ofNat 64 i) j := by
    subst hn; exact memRegion_split a i j (by omega)
  rw [h _ 8 184 192 rfl (by decide), h _ 8 176 184 rfl (by decide), h _ 4 172 176 rfl (by decide), h _ 4 168 172 rfl (by decide),
    h _ 4 164 168 rfl (by decide), h _ 28 136 164 rfl (by decide), h _ 8 128 136 rfl (by decide)]
  simp only [BitVec.add_assoc]
  rfl

theorem open32 {a : BitVec 64} {k : Nat} {F : SepProp} {m : DataMem} (hk : 4 * k ≤ 2 ^ 64)
    (hm : m ⊨ memRegion a (4 * k) ∗ F) : ∃ ws : List (BitVec 32), ws.length = k ∧ m ⊨ X86WP.Heap.pointsToWords32 a ws ∗ F := by
  have h := Satisfies.mono (sepConj_mono_left (region32 k a hk)) hm
  rw [sepExists_sepConj] at h
  obtain ⟨h1, ⟨ws, hw⟩, h2⟩ := h
  dsimp only at hw
  rw [sepConj_assoc, pure_sepConj] at hw
  exact ⟨ws, hw.1, h1, hw.2, h2⟩

theorem open4 {a : BitVec 64} {F : SepProp} {m : DataMem} (hm : m ⊨ memRegion a 4 ∗ F) :
    ∃ v : BitVec 32, m ⊨ (a ↦₃₂ v) ∗ F := by
  have h := Satisfies.mono (sepConj_mono_left (region4 a)) hm
  rw [sepExists_sepConj] at h
  obtain ⟨h1, ⟨w, hw⟩, h2⟩ := h
  exact ⟨w, h1, hw, h2⟩

/-- The reader's own memory at the entry: what the entry writes. -/
def RdW (S : BitVec 64) : SepProp :=
  memRegion (S + 2097152#64) 8 ∗ memRegion (S + 2162688#64) 8 ∗ memRegion (S + 2359296#64) 8 ∗
    memRegion (S + 2424832#64) 8 ∗ memRegion (S + 2424840#64) 8 ∗ memRegion (S + 2424848#64) 4 ∗ memRegion (S + 2424888#64) 8

/-- The reader's own memory at the entry: what the entry leaves, the values as lists. -/
def RdK (S : BitVec 64) (z1 z2 : List (BitVec 64)) (vn vm vl : List (BitVec 32)) (w v : BitVec 32) : SepProp :=
  ((S + 2097160#64) ↦₆₄* z1) ∗ (X86WP.Heap.pointsToWords32 (S + 2129920#64) vn) ∗
    ((S + 2162696#64) ↦₆₄* z2) ∗ (X86WP.Heap.pointsToWords32 (S + 2195456#64) vm) ∗
    ((S + 2359304#64) ↦₆₄* z2) ∗ (X86WP.Heap.pointsToWords32 (S + 2392064#64) vl) ∗
    ((S + 2424852#64) ↦₃₂ w) ∗ ((S + 2424856#64) ↦₃₂ v) ∗ memRegion (S + 2424860#64) 28 ∗ memRegion (S + 2424896#64) 128

/-- The masks opened: the word of the line and the two lists. -/
theorem mk_open (S : BitVec 64) : MkRest S ⊢ ∃∗ a : BitVec 32, ∃∗ mn : List (BitVec 32), ∃∗ ml : List (BitVec 32), ⌜mn.length = 4096 ∧ ml.length = 1024⌝ ∗ MkCells S a mn ml := by
  unfold MkRest ConLecheX86.Prove.F1.Apply.MaskScr MkCells
  rw [show (20480 : Nat) = 4 * 4096 + 4 * 1024 from rfl, memRegion_split (S + 3112960#64) (4 * 4096) (4 * 1024) (by decide),
    show S + 3112960#64 + BitVec.ofNat 64 (4 * 4096) = S + 3129344#64 by rw [BitVec.add_assoc]; rfl]
  refine entails_trans (sepConj_mono (sepConj_mono_left (region4 _)) (sepConj_mono (region32 4096 _ (by decide)) (region32 1024 _ (by decide)))) ?_
  simp only [sepExists_sepConj, sepConj_sepExists]
  refine sepExists_elim fun ml => sepExists_elim fun mn => sepExists_elim fun a => ?_
  refine entails_trans ?_ (sepExists_intro a)
  refine entails_trans ?_ (sepExists_intro mn)
  refine entails_trans ?_ (sepExists_intro ml)
  have e : ∀ (P Q : Prop) (A B C D : SepProp), ((A ∗ B) ∗ (⌜P⌝ ∗ C) ∗ (⌜Q⌝ ∗ D)) = (⌜P⌝ ∗ ⌜Q⌝ ∗ (A ∗ B ∗ C ∗ D)) := by intros; ac_rfl
  rw [e]
  exact pure_elim fun h1 => pure_elim fun h2 => pure_intro (⟨h1, h2⟩ : mn.length = 4096 ∧ ml.length = 1024)

/-- The masks closed again. -/
theorem mk_close {S : BitVec 64} {a : BitVec 32} {mn ml : List (BitVec 32)} (h : mn.length = 4096 ∧ ml.length = 1024) : MkCells S a mn ml ⊢ MkRest S := by
  have e1 := words32_reg mn (S + 3112960#64) (by omega)
  have e2 := words32_reg ml (S + 3129344#64) (by omega)
  rw [h.1] at e1; rw [h.2] at e2
  unfold MkRest ConLecheX86.Prove.F1.Apply.MaskScr MkCells
  rw [show (20480 : Nat) = 4 * 4096 + 4 * 1024 from rfl, memRegion_split (S + 3112960#64) (4 * 4096) (4 * 1024) (by decide),
    show S + 3112960#64 + BitVec.ofNat 64 (4 * 4096) = S + 3129344#64 by rw [BitVec.add_assoc]; rfl, sepConj_assoc]
  exact sepConj_mono (pts4 _ _) (sepConj_mono_right (sepConj_mono e1 e2))

/-- **At the entry**: the values are lists of the right lengths. -/
theorem rdTab_open {S : BitVec 64} {F : SepProp} {m : DataMem} (hm : m ⊨ RdTab S ∗ F) :
    ∃ (vn vm vl : List (BitVec 32)) (w v : BitVec 32), vn.length = 8192 ∧ vm.length = 2048 ∧ vl.length = 2048 ∧
      m ⊨ RdW S ∗ RdK S (List.replicate 4095 0#64) (List.replicate 1023 0#64) vn vm vl w v ∗ (MkRest S ∗ F) := by
  unfold RdTab RdKeys at hm
  generalize hM : MkRest S = M at hm ⊢
  rw [words_split] at hm
  generalize hK1 : ((S + 2097160#64) ↦₆₄* List.replicate 4095 0#64) = K1 at hm
  generalize hK2 : ((S + 2162696#64) ↦₆₄* List.replicate 1023 0#64) = K2 at hm
  generalize hK3 : ((S + 2359304#64) ↦₆₄* List.replicate 1023 0#64) = K3 at hm
  generalize hB1 : memRegion (S + 2097152#64) 8 = B1 at hm
  generalize hB2 : memRegion (S + 2162688#64) 8 = B2 at hm
  generalize hB3 : memRegion (S + 2359296#64) 8 = B3 at hm
  generalize hC1 : memRegion (S + 2424832#64) 8 = C1 at hm
  generalize hC2 : memRegion (S + 2424840#64) 8 = C2 at hm
  generalize hC3 : memRegion (S + 2424848#64) 4 = C3 at hm
  generalize hC4 : memRegion (S + 2424860#64) 28 = C4 at hm
  generalize hC5 : memRegion (S + 2424888#64) 8 = C5 at hm
  generalize hC6 : memRegion (S + 2424896#64) 128 = C6 at hm
  have h1 : m ⊨ memRegion (S + 2129920#64) (4 * 8192) ∗ (memRegion (S + 2195456#64) (4 * 2048) ∗ (memRegion (S + 2392064#64) (4 * 2048) ∗
      (memRegion (S + 2424852#64) 4 ∗ (memRegion (S + 2424856#64) 4 ∗
        (B1 ∗ K1 ∗ B2 ∗ K2 ∗ B3 ∗ K3 ∗ C1 ∗ C2 ∗ C3 ∗ C4 ∗ C5 ∗ C6 ∗ M ∗ F))))) := by
    have e : ∀ (A1 A2 A3 A4 A5 : SepProp), (((B1 ∗ K1 ∗ A1 ∗ B2 ∗ K2 ∗ A2 ∗ B3 ∗ K3 ∗ A3 ∗ C1 ∗ C2 ∗ C3 ∗ A4 ∗ A5 ∗ C4 ∗ C5 ∗ C6) ∗ M) ∗ F) =
        (A1 ∗ (A2 ∗ (A3 ∗ (A4 ∗ (A5 ∗ (B1 ∗ K1 ∗ B2 ∗ K2 ∗ B3 ∗ K3 ∗ C1 ∗ C2 ∗ C3 ∗ C4 ∗ C5 ∗ C6 ∗ M ∗ F)))))) := by
      intros; ac_rfl
    rw [e] at hm; exact hm
  obtain ⟨vn, l1, h1⟩ := open32 (by decide) h1
  rw [sepConj_left_comm] at h1
  obtain ⟨vm, l2, h1⟩ := open32 (by decide) h1
  rw [sepConj_left_comm _ (memRegion (S + 2392064#64) (4 * 2048)), sepConj_left_comm _ (memRegion (S + 2392064#64) (4 * 2048))] at h1
  obtain ⟨vl, l3, h1⟩ := open32 (by decide) h1
  rw [sepConj_left_comm _ (memRegion (S + 2424852#64) 4), sepConj_left_comm _ (memRegion (S + 2424852#64) 4),
    sepConj_left_comm _ (memRegion (S + 2424852#64) 4)] at h1
  obtain ⟨w, h1⟩ := open4 h1
  rw [sepConj_left_comm _ (memRegion (S + 2424856#64) 4), sepConj_left_comm _ (memRegion (S + 2424856#64) 4),
    sepConj_left_comm _ (memRegion (S + 2424856#64) 4), sepConj_left_comm _ (memRegion (S + 2424856#64) 4)] at h1
  obtain ⟨v, h1⟩ := open4 h1
  refine ⟨vn, vm, vl, w, v, l1, l2, l3, ?_⟩
  unfold RdW RdK
  rw [hK1, hK2, hK3, hB1, hB2, hB3, hC1, hC2, hC3, hC4, hC5, hC6]
  have e : ∀ (A1 A2 A3 A4 A5 : SepProp), ((B1 ∗ B2 ∗ B3 ∗ C1 ∗ C2 ∗ C3 ∗ C5) ∗ (K1 ∗ A1 ∗ K2 ∗ A2 ∗ K3 ∗ A3 ∗ A4 ∗ A5 ∗ C4 ∗ C6) ∗ (M ∗ F)) =
        (A5 ∗ (A4 ∗ (A3 ∗ (A2 ∗ (A1 ∗ (B1 ∗ K1 ∗ B2 ∗ K2 ∗ B3 ∗ K3 ∗ C1 ∗ C2 ∗ C3 ∗ C4 ∗ C5 ∗ C6 ∗ M ∗ F)))))) := by
      intros; ac_rfl
  rw [e]; exact h1

/-- `rdTab_open` under a WP judgement. -/
theorem wpS_rdTab [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P : SepProp}
    (S : BitVec 64) (F : SepProp) (hP : P ⊢ RdTab S ∗ F)
    (h : ∀ (z1 z2 : List (BitVec 64)) (vn vm vl : List (BitVec 32)) (w v : BitVec 32) (a : BitVec 32) (mn ml : List (BitVec 32)), z1 = List.replicate 4095 0#64 →
      z2 = List.replicate 1023 0#64 → vn.length = 8192 → vm.length = 2048 → vl.length = 2048 → (mn.length = 4096 ∧ ml.length = 1024) →
      wpS p Q E s (Satisfies (RdW S ∗ (RdK S z1 z2 vn vm vl w v ∗ MkCells S a mn ml) ∗ F))) : wpS p Q E s (Satisfies P) := by
  intro m hm
  obtain ⟨vn, vm, vl, w, v, l1, l2, l3, hm⟩ := rdTab_open (Satisfies.mono hP hm)
  rw [← sepConj_assoc, ← sepConj_assoc, sepConj_comm (_ ∗ _) (MkRest S), sepConj_assoc] at hm
  replace hm := Satisfies.mono (sepConj_mono_left (mk_open S)) hm
  simp only [sepExists_sepConj, sepConj_assoc] at hm
  obtain ⟨g1, ⟨a, mn, ml, hg⟩, h2⟩ := hm
  dsimp only at hg
  rw [pure_sepConj] at hg
  refine h _ _ vn vm vl w v a mn ml rfl rfl l1 l2 l3 hg.1 m ?_
  have hm' : m ⊨ MkCells S a mn ml ∗ (RdW S ∗ RdK S (List.replicate 4095 0#64) (List.replicate 1023 0#64) vn vm vl w v) ∗ F := ⟨g1, by rw [← sepConj_assoc]; simpa only [sepConj_assoc] using hg.2, h2⟩
  rw [show ∀ A B C D : SepProp, (A ∗ ((B ∗ C) ∗ D)) = (C ∗ (A ∗ B) ∗ D) by intros; ac_rfl]
  exact hm'

/-- A word of 32 bits opened under a WP judgement. -/
theorem wpS_open4 [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P : SepProp}
    (a : BitVec 64) (F : SepProp) (hP : P ⊢ memRegion a 4 ∗ F)
    (h : ∀ v : BitVec 32, wpS p Q E s (Satisfies ((a ↦₃₂ v) ∗ F))) : wpS p Q E s (Satisfies P) := by
  intro m hm
  obtain ⟨v, hm⟩ := open4 (Satisfies.mono hP hm)
  exact h v m hm

/-- The reader's memory may be left as it stands: the keys are 0 but for the first of each table. -/
structure RdClean (g : Rd) : Prop where
  kn : ∃ a, g.kn = a :: List.replicate 4095 0#64
  km : ∃ a, g.km = a :: List.replicate 1023 0#64
  kl : ∃ a, g.kl = a :: List.replicate 1023 0#64
  vn : g.vn.length = 8192
  vm : g.vm.length = 2048
  vl : g.vl.length = 2048
  msk : g.mn.length = 4096 ∧ g.ml.length = 1024

/-- **At the exit.** -/
theorem rdCells_tab {S : BitVec 64} {g : Rd} (h : RdClean g) : RdCells S g ⊢ RdTab S := by
  obtain ⟨⟨a, hkn⟩, ⟨b, hkm⟩, ⟨c, hkl⟩, h1, h2, h3, h4⟩ := h
  have e1 := words32_reg g.vn (S + 2129920#64) (by omega)
  have e2 := words32_reg g.vm (S + 2195456#64) (by omega)
  have e3 := words32_reg g.vl (S + 2392064#64) (by omega)
  rw [h1] at e1; rw [h2] at e2; rw [h3] at e3
  unfold RdCells RdTab RdKeys
  rw [hkn, hkm, hkl, words_split, pointsToWords64_cons, pointsToWords64_cons, pointsToWords64_cons]
  have a1 : S + 2097152#64 + 8#64 = S + 2097160#64 := by rw [BitVec.add_assoc]; rfl
  have a2 : S + 2162688#64 + 8#64 = S + 2162696#64 := by rw [BitVec.add_assoc]; rfl
  have a3 : S + 2359296#64 + 8#64 = S + 2359304#64 := by rw [BitVec.add_assoc]; rfl
  rw [a1, a2, a3]
  simp only [sepConj_assoc]
  exact sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (entails_refl _) (sepConj_mono e1
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (entails_refl _) (sepConj_mono e2
      (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (entails_refl _) (sepConj_mono e3
        (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pts4 _ _)
          (sepConj_mono (pts4 _ _) (sepConj_mono (pts4 _ _) (sepConj_mono (entails_refl _)
            (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (entails_refl _) (mk_close h4)))))))))))))))))

/-! ## The frame -/

/-- The frame's 40 bytes of locals. -/
theorem locals_split (r : BitVec 64) : memRegion r 40 = (memRegion r 8 ∗ memRegion (r + 8#64) 8 ∗ memRegion (r + 16#64) 4 ∗
    memRegion (r + 20#64) 4 ∗ memRegion (r + 24#64) 8 ∗ memRegion (r + 32#64) 8) := by
  have h (a : BitVec 64) (i j n : Nat) (hn : n = i + j) (hj : n ≤ 1000) : memRegion a n = memRegion a i ∗ memRegion (a + BitVec.ofNat 64 i) j := by
    subst hn; exact memRegion_split a i j (by omega)
  rw [h _ 8 32 40 rfl (by decide), h _ 8 24 32 rfl (by decide), h _ 4 20 24 rfl (by decide), h _ 4 16 20 rfl (by decide),
    h _ 8 8 16 rfl (by decide)]
  simp only [BitVec.add_assoc]
  rfl

/-- The frame's grant of `dc + 80` bytes below the entry `rsp` `r + 72`, as the loop holds it. -/
theorem grant_frame2 (r : BitVec 64) (dc : Nat) (hd : dc + 80 < 2 ^ 64) :
    memRegion (r + 72#64 - BitVec.ofNat 64 (dc + 80)) (dc + 80) =
      (memRegion (r + 64#64) 8 ∗ memRegion (r + 56#64) 8 ∗ memRegion (r + 48#64) 8 ∗ memRegion (r + 40#64) 8 ∗
        memRegion r 8 ∗ memRegion (r + 8#64) 8 ∗ memRegion (r + 16#64) 4 ∗ memRegion (r + 20#64) 4 ∗ memRegion (r + 24#64) 8 ∗
        memRegion (r + 32#64) 8 ∗ memRegion (r - 8#64) 8 ∗ memRegion (r - 8#64 - BitVec.ofNat 64 dc) dc) := by
  have h (a b : BitVec 64) (i d e : Nat) (hd : d < 2 ^ 64) (hi : i ≤ d) (he : e = d - i) (hb : b = a - BitVec.ofNat 64 i) :
      memRegion (a - BitVec.ofNat 64 d) d = memRegion b i ∗ memRegion (b - BitVec.ofNat 64 e) e := by
    subst he; subst hb
    rw [memRegion_split_top hi hd]
    congr 2
    bv_omega
  rw [h (r + 72#64) (r + 64#64) 8 (dc + 80) (dc + 72) hd (by omega) (by omega) (by bv_omega),
    h (r + 64#64) (r + 56#64) 8 (dc + 72) (dc + 64) (by omega) (by omega) (by omega) (by bv_omega),
    h (r + 56#64) (r + 48#64) 8 (dc + 64) (dc + 56) (by omega) (by omega) (by omega) (by bv_omega),
    h (r + 48#64) (r + 40#64) 8 (dc + 56) (dc + 48) (by omega) (by omega) (by omega) (by bv_omega),
    h (r + 40#64) r 40 (dc + 48) (dc + 8) (by omega) (by omega) (by omega) (by bv_omega),
    h r (r - 8#64) 8 (dc + 8) dc (by omega) (by omega) (by omega) (by bv_omega), locals_split]
  simp only [sepConj_assoc]

/-- The same from the entry's `rsp` `a`. -/
theorem grant_entry2 (a : BitVec 64) (dc : Nat) (hd : dc + 80 < 2 ^ 64) :
    memRegion (a - BitVec.ofNat 64 (dc + 80)) (dc + 80) =
      (memRegion (a - 8#64) 8 ∗ memRegion (a - 16#64) 8 ∗ memRegion (a - 24#64) 8 ∗ memRegion (a - 32#64) 8 ∗
        memRegion (a - 72#64) 8 ∗ memRegion (a - 64#64) 8 ∗ memRegion (a - 56#64) 4 ∗ memRegion (a - 52#64) 4 ∗
        memRegion (a - 48#64) 8 ∗ memRegion (a - 40#64) 8 ∗ memRegion (a - 80#64) 8 ∗
        memRegion (a - 80#64 - BitVec.ofNat 64 dc) dc) := by
  have h := grant_frame2 (a - 72#64) dc hd
  rw [show a - 72#64 + 72#64 = a by bv_omega, show a - 72#64 + 64#64 = a - 8#64 by bv_omega,
    show a - 72#64 + 56#64 = a - 16#64 by bv_omega, show a - 72#64 + 48#64 = a - 24#64 by bv_omega,
    show a - 72#64 + 40#64 = a - 32#64 by bv_omega, show a - 72#64 + 8#64 = a - 64#64 by bv_omega,
    show a - 72#64 + 16#64 = a - 56#64 by bv_omega, show a - 72#64 + 20#64 = a - 52#64 by bv_omega,
    show a - 72#64 + 24#64 = a - 48#64 by bv_omega, show a - 72#64 + 32#64 = a - 40#64 by bv_omega,
    show a - 72#64 - 8#64 = a - 80#64 by bv_omega] at h
  exact h

/-- A place in the reader's own memory may be written. -/
theorem rdTab_wr [XHost] {S : BitVec 64} (h : RdTabAcc S) (o n : Nat) (h1 : 2097152 ≤ o) (h2 : o + n ≤ 2425024) :
    WrOK (S + BitVec.ofNat 64 o) n := by
  refine WrOK.within h.1.1 ?_
  have e : (S + BitVec.ofNat 64 o - (S + 2097152#64)).toNat = o - 2097152 := by
    rw [show S + BitVec.ofNat 64 o - (S + 2097152#64) = BitVec.ofNat 64 o - 2097152#64 by generalize BitVec.ofNat 64 o = y; bv_omega,
      BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  rw [e]; omega

/-- A place among the masks beside the tables may be written. -/
theorem mkTab_wr [XHost] {S : BitVec 64} (h : RdTabAcc S) (o n : Nat) (h1 : 3112960 ≤ o) (h2 : o + n ≤ 3133440) : WrOK (S + BitVec.ofNat 64 o) n := by
  refine WrOK.within h.1.2 ?_
  have e : (S + BitVec.ofNat 64 o - (S + 3112960#64)).toNat = o - 3112960 := by
    rw [show S + BitVec.ofNat 64 o - (S + 3112960#64) = BitVec.ofNat 64 o - 3112960#64 by generalize BitVec.ofNat 64 o = y; bv_omega,
      BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  rw [e]; omega

theorem rdTab_rd [XHost] {S : BitVec 64} (h : RdTabAcc S) (o n : Nat) (h1 : 2097152 ≤ o) (h2 : o + n ≤ 2425024) :
    RdOK (S + BitVec.ofNat 64 o) n := RdOK.of_wr (rdTab_wr h o n h1 h2)

variable {V : Tables2} {W : RestView} [XHost]

/-- `LoopMem` from the entry's `rsp` `a`. -/
theorem loopMem_entry (a : BitVec 64) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData)
    (q : PImg V (withTab W)) (g : Rd) : LoopMem dc x R ra t q g (a - 72#64) =
    ((a ↦₆₄ ra.toBitVec) ∗ ((a - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
      ((a - 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((a - 24#64) ↦₆₄ t.regs.r12.toBitVec) ∗
      ((a - 32#64) ↦₆₄ t.regs.r13.toBitVec) ∗ ((a - 72#64) ↦₆₄ g.fn) ∗ ((a - 64#64) ↦₆₄ g.ie) ∗ ((a - 56#64) ↦₃₂ g.off) ∗
      ((a - 52#64) ↦₃₂ g.w20) ∗ ((a - 48#64) ↦₆₄ g.cnt) ∗
      ((a - 40#64) ↦₆₄ (x.base + BitVec.ofNat 64 (enc x.ls).length)) ∗
      memRegion (a - 80#64) 8 ∗ memRegion (a - 80#64 - BitVec.ofNat 64 dc) dc ∗
      (((x.base ↦ᵣ x.L) ∗ (PfNat.nilAddr ↦ᵣ nilBytes) ∗ W.ro ∗
        PCells V W t.regs.r15.toBitVec t.regs.r14.toBitVec (toW q) ∗ RdCells t.regs.r14.toBitVec g) ∗ R)) := by
  unfold LoopMem
  rw [show a - 72#64 + 72#64 = a by bv_omega, show a - 72#64 + 64#64 = a - 8#64 by bv_omega,
    show a - 72#64 + 56#64 = a - 16#64 by bv_omega, show a - 72#64 + 48#64 = a - 24#64 by bv_omega,
    show a - 72#64 + 40#64 = a - 32#64 by bv_omega, show a - 72#64 + 8#64 = a - 64#64 by bv_omega,
    show a - 72#64 + 16#64 = a - 56#64 by bv_omega, show a - 72#64 + 20#64 = a - 52#64 by bv_omega,
    show a - 72#64 + 24#64 = a - 48#64 by bv_omega, show a - 72#64 + 32#64 = a - 40#64 by bv_omega,
    show a - 72#64 - 8#64 = a - 80#64 by bv_omega]

/-- The loop's memory without the reader's own. -/
def LoopF (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (q : PImg V (withTab W)) (g : Rd)
    (r : BitVec 64) : SepProp :=
  ((r + 72#64) ↦₆₄ ra.toBitVec) ∗ ((r + 64#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
  ((r + 56#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((r + 48#64) ↦₆₄ t.regs.r12.toBitVec) ∗
  ((r + 40#64) ↦₆₄ t.regs.r13.toBitVec) ∗ (r ↦₆₄ g.fn) ∗ ((r + 8#64) ↦₆₄ g.ie) ∗ ((r + 16#64) ↦₃₂ g.off) ∗
  ((r + 20#64) ↦₃₂ g.w20) ∗ ((r + 24#64) ↦₆₄ g.cnt) ∗
  ((r + 32#64) ↦₆₄ (x.base + BitVec.ofNat 64 (enc x.ls).length)) ∗
  memRegion (r - 8#64) 8 ∗ memRegion (r - 8#64 - BitVec.ofNat 64 dc) dc ∗
  (x.base ↦ᵣ x.L) ∗ (PfNat.nilAddr ↦ᵣ nilBytes) ∗ W.ro ∗ PCells V W t.regs.r15.toBitVec t.regs.r14.toBitVec (toW q) ∗ R

theorem loopMem_rd (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (q : PImg V (withTab W))
    (g : Rd) (r : BitVec 64) : LoopMem dc x R ra t q g r = (RdCells t.regs.r14.toBitVec g ∗ LoopF dc x R ra t q g r) := by
  unfold LoopMem LoopF
  generalize RdCells t.regs.r14.toBitVec g = C
  ac_rfl

/-- The callee's stack at a call from a loop cut (`rsp` = `r`, the entry's `rsp` `r + 72`). -/
theorem stk_call2 {dc : Nat} {r tr : BitVec 64} (hsp : tr = r + 72#64) (hstk : StackAt (dc + 80) tr)
    (hdc : dc + 88 < 2 ^ 64) : StackAt dc (r - 8) := by
  subst hsp
  have e : r - 8 - BitVec.ofNat 64 dc = r + 72#64 - BitVec.ofNat 64 (dc + 80) := by
    rw [BitVec.ofNat_add]; generalize BitVec.ofNat 64 dc = D; bv_omega
  refine ⟨hstk.1.within ?_, hstk.2.within ?_⟩ <;> rw [e, BitVec.sub_self, BitVec.toNat_zero] <;> omega

/-- A give-up of a callee called at `s` (`r14`, `r15` there as at the entry `t`): `ps_lines`' end. -/
theorem ps_end2 {room : Room} {d : Nat} {x : LsArgs V W} {R : SepProp} {ra : Int64} {t s st : MachineData}
    {a : Int64} (h14 : s.regs.r14 = t.regs.r14) (h15 : s.regs.r15 = t.regs.r15) (hkept : Kept t s)
    (hends : GiveUpAt s a st) (hm : st.dmem ⊨ anyHeap ∗ R) :
    (ConLecheX86.F2.Prove.Twin.psLinesCT V W room).Outcome d x R ra t ⟨st, a⟩ :=
  Or.inr ⟨⟨hends.1, hends.2.1.trans h14, hends.2.2.1.trans h15, hends.2.2.2.1, Kept.trans' hkept hends.2.2.2.2⟩, hm⟩

/-- **A return of `ps_lines`**: what the contract's outcome asks, from the loop's memory at the cut's `rsp` `r` when the tables are
clean. -/
theorem ps_ret2 {room : Room} {dc : Nat} (hdc : dc + 88 < 2 ^ 64) {x : LsArgs V (withTab W)} {R : SepProp} {ra : Int64}
    {t st : MachineData} {r : BitVec 64} (p' : PState) (q' : PImg V (withTab W)) (g : Rd) (hg : RdClean g)
    (hr : t.regs.rsp.toBitVec = r + 72#64) (hrsp : st.regs.rsp.toBitVec = r + 80#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : linesM room x.p x.ls = .ok p' ∧ POK V (withTab W) p' q' ∧
      PAcc V (withTab W) t.regs.r15.toBitVec t.regs.r14.toBitVec q' ∧ Grow2 x.q.img q'.img ∧ (withTab W).keep x.q.wi q'.wi ∧
      ConLecheX86.Prove.Twin.IdKeepW x.q.ids q'.ids)
    (hm : st.dmem ⊨ LoopMem dc x R ra t q' g r) :
    (ConLecheX86.F2.Prove.Twin.psLinesCT V (withTab W) room).Outcome (dc + 80) x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨by rw [hrsp, hr]; bv_omega, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by omega)
  rw [hr, grant_frame2 r dc (by omega)]
  simp only [ConLecheX86.F2.Prove.Twin.psLinesCT, MachineData.noMem]
  refine Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
    (Entails.sepExists_right p' (Entails.sepExists_right q' (SepProp.pure_intro hres)))))) ?_
  simp only [LoopMem] at hm
  refine Satisfies.mono ?_ hm
  rw [PCells_withTab]
  show _ ⊢ _ ∗ _ ∗ ((x.base ↦ᵣ x.L) ∗ (PfNat.nilAddr ↦ᵣ nilBytes) ∗ W.ro ∗ _) ∗ R
  simp only [sepConj_assoc]
  exact sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
      (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pts4 _ _)
        (sepConj_mono (pts4 _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
          (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
            (sepConj_mono_left (rdCells_tab hg))))))))))))))))))

end ConLecheX86.F2.Prove.F1.PsLines2
