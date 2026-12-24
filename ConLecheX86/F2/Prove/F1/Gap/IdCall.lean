import ConLecheX86.F2.Prove.F1.Gap.FarOK
import ConLecheX86.Hand.Prove.F1.PgTmplInB
import X86WP.Mech.Conseq

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model.Renum
open ConLeche.Json (parseValue parseNumber skipWs)
open ConLecheX86.Prove.Exit (GiveUpAt)
open ConLecheX86.Prove.F1 (LineArgs LineInv line bytesU)
open ConLecheX86.Prove.F1.PsView (LineAt)
open ConLecheX86.Prove.F1.Apply (IdImg xmB)
open ConLecheX86.Hand.Prove.F1.Far (FarImg FarCells)

namespace ConLecheX86.F2.Prove.F1.Gap

/-- The law of the id maps, the mark set meanwhile. -/
theorem GapOK.mark {p : ConLecheX86.Model.Parse.PState} {m : RenMap} {img : ConLecheX86.Prove.Store.StoreImg2} {ids : IdImg} {g : Bool} (h : GapOK p m img ids g) (g' : Bool)
    (hg : g = true → g' = true) : GapOK p m img ids g' :=
  { h with nm := h.nm.mark g' hg, lv := h.lv.mark g' hg, ex := h.ex.mark g' hg }

/-- **The line lies in the input's pieces**, at every place of it. -/
def LineIn (cs : Chunks) (base : BitVec 64) (L : List (BitVec 8)) : Prop :=
  ∀ j n, j + n ≤ L.length → readAt cs (base + BitVec.ofNat 64 j) n = some ((L.drop j).take n)

variable [XHost]

/-- The ghost values of a call at the place `j` of the line `L`. -/
structure IdAtA where
  base : BitVec 64
  L : List (BitVec 8)
  j : Nat
  κ : Nat
  own : Bool
  m : RenMap
  r : RenMap
  ids : IdImg
  g : Bool
  cs : Chunks
  F : FarImg
  fs : Fars

/-- **What is read at the place `j`**: the number `v` up to `j + n`. -/
structure NumAt (L : List (BitVec 8)) (j n v : Nat) : Prop where
  pos : 0 < n
  le : j + n ≤ L.length
  nolf : 0x0A#8 ∉ L.take (j + n)
  value : parseValue (line (L.drop j)) = some (.num (v : Int), line (L.drop (j + n)))
  number : parseNumber (line (L.drop j)) = some ((v : Int), line (L.drop (j + n)))
  ws : skipWs (line (L.drop j)) = line (L.drop j)

/-- `ps_id`'s contract at a place of the line, the whole line lent. -/
def psIdAtC : Contract IdAtA where
  pre x t := (x.base ↦ᵣ x.L) ∗ chunkCells x.cs ∗ GCells t.regs.r14.toBitVec x.ids x.g ∗ FarCells t.regs.r14.toBitVec x.F
  args x t := t.regs.rdi.toBitVec = x.base + BitVec.ofNat 64 x.j ∧ LineAt x.L ∧ 0x0A#8 ∉ x.L.take x.j ∧ x.j ≤ x.L.length ∧ 1 ≤ x.κ ∧ x.κ ≤ 3 ∧
    t.regs.rsi.toBitVec = BitVec.ofNat 64 (x.κ + if x.own then 256 else 0) ∧ FarOK x.m x.r x.ids x.g x.cs x.F x.fs ∧ (x.own = true → OffOK x.ids) ∧ LineIn x.cs x.base x.L
  post x t s := ∃∗ ids' : IdImg, ∃∗ g' : Bool, ∃∗ F' : FarImg, ∃∗ fs' : Fars,
    ⌜Turned x.own x.g g' x.ids ids' ∧ FarOK x.m x.r ids' g' x.cs F' fs' ∧ F'.base = x.F.base ∧ F'.ws.length = x.F.ws.length ∧ (x.g = true → g' = true) ∧
      Stands (renAt x.m x.κ) (renAt x.r x.κ) (numOf (x.L.drop x.j)) s.regs.rax.toBitVec.toNat ∧
      (x.own = false → g' = x.g ∧ F' = x.F ∧ fs' = x.fs) ∧
      (x.own = true → Own (farAt fs' x.κ) (numOf (x.L.drop x.j)) s.regs.rax.toBitVec.toNat ∨ ids'.cap ≤ s.regs.rax.toBitVec.toNat)⌝ ∗
    ((x.base ↦ᵣ x.L) ∗ chunkCells x.cs ∗ GCells t.regs.r14.toBitVec ids' g' ∗ FarCells t.regs.r14.toBitVec F')
  res x t s := (∃ n, NumAt x.L x.j n (numOf (x.L.drop x.j)) ∧ s.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 (x.j + n)) ∧ s.regs.rsi = t.regs.rsi ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.r8 = t.regs.r8 ∧ s.regs.r9 = t.regs.r9 ∧
    s.regs.r10 = t.regs.r10 ∧ s.regs.r11 = t.regs.r11
  ends _ t a s := GiveUpAt t a s
  acc x t := RdOK x.base x.L.length ∧ (∀ c ∈ x.cs, RdOK c.1 c.2.length) ∧ WrOK t.regs.r14.toBitVec 4096 ∧ x.F.acc ∧
    (x.own = true → WrOK (xmB x.ids.ex.base) (4 * x.ids.xl))

omit [XHost] in
/-- What `ps_id` read from the place `j` on, said of the line. -/
theorem numAt_of {L : List (BitVec 8)} {j : Nat} {p rdx : BitVec 64} (hj : j ≤ L.length) (hnl : 0x0A#8 ∉ L.take j) (h : IdRead ⟨p, L.drop j⟩ rdx) :
    ∃ n, NumAt L j n (numOf (L.drop j)) ∧ rdx = p + BitVec.ofNat 64 n := by
  obtain ⟨n, hdx, hn, hlf, hpn⟩ := h
  dsimp only at hdx hn hlf hpn
  rw [List.length_drop] at hn
  obtain ⟨hpv, hlt⟩ := ConLecheX86.Prove.F1.PgLine.parseValue_of_number_pj hpn
  have hd : (line (L.drop j)).drop n = line (L.drop (j + n)) := by
    rw [ConLecheX86.Prove.F1.PgLine.line_drop_eq_pj (by rw [List.length_drop]; omega) hlf, List.drop_drop]
  rw [hd] at hpv hpn
  refine ⟨n, ⟨?_, by omega, ConLecheX86.Prove.F1.PgLine.nolf_add_pj hnl hlf, hpv, hpn, ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.ws_num_tmpl hpn⟩, hdx⟩
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0; rw [Nat.add_zero, hpn] at *; exact absurd hlt (by simp)
  · exact h0

omit [XHost] in
theorem line_fore (D R T : SepProp) : (T ∗ D) ∗ R ⊢ (D ∗ R) ∗ T := Entails.of_eq (by ac_rfl)

omit [XHost] in
theorem line_back (φ : Prop) (D R T : SepProp) : (⌜φ⌝ ∗ (D ∗ R)) ∗ T ⊢ ⌜φ⌝ ∗ ((T ∗ D) ∗ R) := Entails.of_eq (by ac_rfl)

omit [XHost] in
/-- What `ps_nat` read from the place `j` on, said of the line. -/
theorem numAt_nat {L : List (BitVec 8)} {j : Nat} {p rax rdx : BitVec 64} (hj : j ≤ L.length) (hnl : 0x0A#8 ∉ L.take j) (h : ConLecheX86.Prove.F1.PsNat.NatRes ⟨p, L.drop j⟩ rax rdx) :
    ∃ n v, NumAt L j n v ∧ rdx = p + BitVec.ofNat 64 n ∧ rax = BitVec.ofNat 64 v ∧ v < 10 ^ 19 := by
  obtain ⟨n, v, hdx, hax, hv, hn, hlf, hpn⟩ := h
  obtain ⟨n', h1, h2⟩ := numAt_of (p := p) (rdx := rdx) hj hnl ⟨n, hdx, hn, hlf, by
    have : numOf (L.drop j) = v := by unfold numOf; rw [hpn]; rfl
    dsimp only; rw [this]; exact hpn⟩
  exact ⟨n', v, by have : numOf (L.drop j) = v := by { unfold numOf; rw [hpn]; rfl }
                   rwa [this] at h1, h2, hax, hv⟩

/-- **`ps_id` at a place of the line.** -/
theorem psIdAt_of {d : Nat} {e : Int64} (h : psIdC.Meets d e) : psIdAtC.Meets d e :=
  Contract.Meets.refine h fun y t _ _ hargs hacc _ => by
    obtain ⟨hdi, hL, hnl, hj, h1, h3, hsi, hF, hO, hin⟩ := hargs
    obtain ⟨hr, hc, hS, hFa, hxm⟩ := hacc
    refine ⟨⟨⟨y.base + BitVec.ofNat 64 y.j, y.L.drop y.j⟩, y.κ, y.own, y.m, y.r, y.ids, y.g, y.cs, y.F, y.fs⟩, y.base ↦ᵣ y.L.take y.j, ?_,
      ⟨hdi, ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.Twin.lineInv_drop_r3 hL hnl, h1, h3, hsi, hF, hO, fun n hn => hin y.j n (by rw [List.length_drop] at hn; omega)⟩,
      ⟨ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.Twin.rd_drop_r3 hr hj, hc, hS, hFa, hxm⟩, fun s => ?_, fun s hs => ?_, fun _ _ h => h⟩
    · show ((y.base ↦ᵣ y.L) ∗ _) ⊢ _
      rw [ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.Twin.lend_split_r3 y.base y.L hj]
      exact line_fore _ _ _
    · show (∃∗ ids' : IdImg, ∃∗ g' : Bool, ∃∗ F' : FarImg, ∃∗ fs' : Fars, _) ∗ _ ⊢ ∃∗ ids' : IdImg, ∃∗ g' : Bool, ∃∗ F' : FarImg, ∃∗ fs' : Fars, _
      simp only [sepExists_sepConj_left]
      refine sepExists_elim fun ids' => sepExists_elim fun g' => sepExists_elim fun F' => sepExists_elim fun fs' => Entails.sepExists_right ids' (Entails.sepExists_right g' (Entails.sepExists_right F' (Entails.sepExists_right fs' ?_)))
      rw [ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.Twin.lend_split_r3 y.base y.L hj]
      exact line_back _ _ _ _
    · obtain ⟨hrd, hs⟩ := hs
      obtain ⟨n, hn, hdx⟩ := numAt_of hj hnl hrd
      exact ⟨⟨n, hn, by rw [hdx, ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.Twin.addr_add_r3]⟩, hs⟩

end ConLecheX86.F2.Prove.F1.Gap
