import ConLecheX86Text.Version14
import ConLecheX86.Prove.F9.ClCheck
import ConLecheX86.Prove.F9.ClPartsELM
import ConLecheX86.F2.Model.Layout
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Prove.F0.LayoutFactsM
import ConLecheX86.F2.Prove.F0.LayoutJoinM

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLecheX86.Check (CallArgs SliceOk)
open ConLecheX86.F2.Model.Layout (W_STACK_LO W_STACK_HI W_STACK_HI_SM C_STACK_SLACK W_END W_SMALL_MIN)
open ConLecheX86.F2.Prove.F0.LayoutMap
open ConLecheX86.Prove.F9.ClCheck
open ConLecheX86.Prove.F9.Decl (room)
open ConLecheX86.Prove.F9.ClCheck.ELM (addr_hole_slotM addr_hole_topM addr_slotM)

namespace ConLecheX86.F2.Prove.F9.ClCheck.ELM

/-- The stack words as numbers, when the region from `W'` holds L bytes and the stack top `h` lies below L. -/
theorem stk_numsM (w : BitVec 64) (L h : Nat) (h1 : w.toNat + L ≤ 2 ^ 64) (hh : h < L) (h8 : 8 ≤ h)
    (hlo : W_STACK_LO + C_STACK_SLACK < L) :
    (w + BitVec.ofNat 64 h).toNat = w.toNat + h ∧
    (w + BitVec.ofNat 64 h - 8#64).toNat = w.toNat + h - 8 ∧
    (w + BitVec.ofNat 64 (W_STACK_LO + C_STACK_SLACK)).toNat = w.toNat + (W_STACK_LO + C_STACK_SLACK) ∧
    (w + BitVec.ofNat 64 W_STACK_LO).toNat = w.toNat + W_STACK_LO := by
  have hw := w.isLt
  rw [addr_slotM w h h8 (by omega)]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)

/-! ## The fields over the map -/

/-- The map the layout lays out for the call. -/
def mapOf (a : CallArgs) : LMap := ofL (Lof a)

/-- A return of the capped `entry_layout`: L is at least `W_SMALL_MIN`. -/
def ElOK (a : CallArgs) : Prop := W_SMALL_MIN ≤ Lof a

theorem mapOf_is {a : CallArgs} (h : ElOK a) : (mapOf a).Is (Lof a) := ofL_is h

theorem mapOf_full {a : CallArgs} (h : W_END ≤ Lof a) : mapOf a = full := by
  unfold mapOf ofL; rw [ite_eq_left h]

/-- The stack top (the S_STACK_TOP word): W' + the map's stack top. -/
def top (a : CallArgs) : BitVec 64 := Wof a + BitVec.ofNat 64 (mapOf a).stackHi

/-- The bottom of the stack area: W' + W_STACK_LO (the same in both maps). -/
def lo (a : CallArgs) : BitVec 64 := Wof a + BitVec.ofNat 64 W_STACK_LO

/-- The arena's base as the layout chose it (the S_ARENA_B word). -/
def B (a : CallArgs) : BitVec 64 := Wof a + BitVec.ofNat 64 (mapOf a).arena

/-- The zero bytes from W' + 2 MiB on but the call slot below the stack top. -/
def Hole (a : CallArgs) : SepProp :=
  zbytes (Wof a + 2097152#64) ((mapOf a).stackHi - 8 - 2097152) ∗ zbytes (top a) (Lof a - (mapOf a).stackHi)

/-- The map's stack top lies between `W_STACK_LO + C_STACK_SLACK` and L. -/
theorem stack_facts {a : CallArgs} (h : ElOK a) :
    W_STACK_LO + C_STACK_SLACK < (mapOf a).stackHi ∧ W_STACK_LO + 8 ≤ (mapOf a).stackHi ∧
      (mapOf a).stackHi < Lof a ∧ (mapOf a).stackHi % 16 = 0 := by
  have hM := mapOf_is h
  have hS := hM.stackOK
  have := hS.lt_small
  exact ⟨hS.slack, hS.room, by unfold ElOK at h; omega, hS.al⟩

theorem hole : ∀ a, BootOK a → ElOK a →
    zbytes (Wof a + 2097152#64) (Lof a - 2097152) ⊢ memRegion (top a - 8#64) 8 ∗ Hole a := by
  intro a _ hok
  obtain ⟨-, h1, h2, -⟩ := stack_facts hok
  have c0 := ConLecheX86.F2.Model.Layout.W_STACK_LO.eq_1
  have e1 : Lof a - 2097152 = ((mapOf a).stackHi - 8 - 2097152) + (8 + (Lof a - (mapOf a).stackHi)) := by
    omega
  have hlt : (mapOf a).stackHi < 2 ^ 64 := by
    have := (mapOf_is hok).stackOK.lt_small
    have : W_SMALL_MIN < 2 ^ 64 := by decide
    omega
  rw [e1, zbytes_split, zbytes_split]
  simp only [Hole, top]
  rw [addr_hole_slotM _ _ (by omega) hlt, addr_hole_topM]
  refine entails_trans (sepConj_mono_right (sepConj_mono_left (zb_region _ _))) ?_
  xent

variable [XHost]

theorem stk : ∀ a, BootOK a → ElOK a → SliceOk a.work a.wlen → WrOK a.work a.wlen →
    StackArea (lo a) (top a - 8#64) ∧ (lo a).toNat + (room + 80) ≤ (top a - 8#64).toNat ∧
      (top a).toNat % 16 = 0 ∧ WrOK (top a - 8#64) 8 := by
  intro a hb hok hs hw
  obtain ⟨hsl, h8, hhL, h16⟩ := stack_facts hok
  have hok' : W_SMALL_MIN ≤ Lof a := hok
  have c0 := ConLecheX86.F2.Model.Layout.W_STACK_LO.eq_1
  have c1 := ConLecheX86.F2.Model.Layout.C_STACK_SLACK.eq_1
  have c2 := ConLecheX86.F2.Model.Layout.W_SMALL_MIN.eq_1
  have hp := padOf_lt a.work
  have hal := wbase_aligned a.work a.wlen hs (by simp only [Lof] at hok'; omega)
  have hwn : (Wof a).toNat = a.work.toNat + (padOf a.work).toNat := hal.1
  have hwa : (Wof a).toNat % 2 ^ 21 = 0 := hal.2
  have hs' : a.work.toNat + a.wlen ≤ 2 ^ 64 := hs
  have hwF : WrOK (Wof a) (Lof a) := wr_from a.work hw (by simp only [Lof] at hok'; omega)
  have hL : (Wof a).toNat + Lof a ≤ 2 ^ 64 := by simp only [Lof]; omega
  obtain ⟨et, er, -, el⟩ := stk_numsM (Wof a) (Lof a) (mapOf a).stackHi hL hhL (by omega) (by omega)
  simp only [lo, top, room]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [er, el]; omega
  · rw [er]; omega
  · rw [er, el, show (Wof a).toNat + (mapOf a).stackHi - 8 + 8 - ((Wof a).toNat + W_STACK_LO) =
      (mapOf a).stackHi - W_STACK_LO by omega]
    exact wr_at hwF W_STACK_LO ((mapOf a).stackHi - W_STACK_LO) (by omega) rfl
  · rw [er, el]; omega
  · rw [et]; omega
  · exact wr_at hwF ((mapOf a).stackHi - 8) 8 (by omega) (addr_slotM _ _ (by omega) (by omega))

open ConLecheX86.Prove.F0.Layout (at' cellsAt cellsAt_filter)
open ConLecheX86.F2.Prove.F0.LayoutJoinM (Args2 entryLayoutJoinC EntryLayoutJoinMeets writesJoinM)
open ConLecheX86.F2.Model.Layout (S_STACK_TOP S_ARENA_B)

def elx (a : CallArgs) : Args2 := ⟨⟨Wof a, a.b.size, Lof a, fun _ => 0#64⟩, 0#32⟩

/-- The text meets the contract, from the named obligation. -/
theorem el (hEL : EntryLayoutJoinMeets) {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.entry_layout k) :
    entryLayoutJoinC.Meets 0 (Kraken.Labels.label! "entry_layout") :=
  hEL hk

theorem el_args : ∀ a (e : MachineData), e.regs.r14.toBitVec = Wof a → BootOK a → SliceOk a.work a.wlen →
    a.b.size < 2 ^ 64 → a.wlen < 2 ^ 64 → entryLayoutJoinC.args (elx a) e := by
  intro a e _ _ _ hb hw
  exact ⟨hb, show a.wlen - (padOf a.work).toNat < 2 ^ 64 by omega⟩

/-- The words the text writes but the stack top and the arena base. -/
def writesNoTopB (M : LMap) (W : BitVec 64) (inl L : Nat) : List (Nat × BitVec 64) :=
  (writesJoinM M W inl L).filter (fun x => !decide (x.1 = S_STACK_TOP ∨ x.1 = S_ARENA_B))

omit [XHost] in
theorem writesJoinM_topB (M : LMap) (W : BitVec 64) (inl L : Nat) :
    (writesJoinM M W inl L).filter (fun x => decide (x.1 = S_STACK_TOP ∨ x.1 = S_ARENA_B)) =
      [(S_STACK_TOP, at' W M.stackHi), (S_ARENA_B, at' W M.arena)] := by
  rfl

omit [XHost] in
theorem cellsAt_writesJoinM_topB (S W : BitVec 64) (M : LMap) (inl L : Nat) :
    cellsAt S (writesJoinM M W inl L) =
      cellsAt S (writesNoTopB M W inl L) ∗ ((S + BitVec.ofNat 64 S_STACK_TOP) ↦₆₄ at' W M.stackHi) ∗
        ((S + BitVec.ofNat 64 S_ARENA_B) ↦₆₄ at' W M.arena) := by
  rw [cellsAt_filter S (writesJoinM M W inl L) (fun x => decide (x.1 = S_STACK_TOP ∨ x.1 = S_ARENA_B)),
    writesJoinM_topB]
  simp only [cellsAt, sepConj_emp]
  rfl

end ConLecheX86.F2.Prove.F9.ClCheck.ELM
