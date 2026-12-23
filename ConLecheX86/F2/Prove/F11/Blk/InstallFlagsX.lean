import ConLecheX86.Prove.F11.Blk.InstallFlagsX
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.Env.BlockView
import ConLecheX86.F2.Store.GenView2

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.Env.Block (setNW setNW_def nwFold)

namespace ConLecheX86.F2.Prove.F11.Blk.IPfx

open ConLecheX86.Prove.F11.Blk.IPfx (iflx_flagX)

/-- The high half of the 64-bit load at unit `i` is unit `i + 1`. -/
theorem u64At_hi (us : List (BitVec 32)) (i : Nat) : (u64At us i).toNat / 2 ^ 32 = (us.getD (i + 1) 0).toNat := by
  have h0 := (us.getD i 0).isLt
  have h1 := (us.getD (i + 1) 0).isLt
  simp only [u64At]
  rw [BitVec.toNat_append_eq_mul_add]
  show ((us.getD (i + 1) 0).toNat * 2 ^ 32 + (us.getD i 0).toNat) / 2 ^ 32 = (us.getD (i + 1) 0).toNat
  omega

/-- A name-word write (unit `h + 4`) keeps the high half of the 64-bit load at every unit `i` but `h + 3`. -/
theorem hi_setNW (ws : List (BitVec 32)) (h v i : Nat) (hi : i ≠ h + 3) :
    (u64At (setNW ws h v) i).toNat / 2 ^ 32 = (u64At ws i).toNat / 2 ^ 32 := by
  rw [u64At_hi, u64At_hi, setNW_def]
  have hne : h + 4 ≠ i + 1 := by omega
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne]

/-- The install's name-word fold keeps the high half of the load at an even unit, when every written name is even. -/
theorem hi_nwFold (ews : List (BitVec 64)) : ∀ (offs : List Nat) (ws : List (BitVec 32)) (i : Nat),
    i % 2 = 0 → (∀ o ∈ offs, ConLecheX86.Prove.Env.Block.nameAt ews o % 2 = 0) →
    (u64At (nwFold ews ws offs) i).toNat / 2 ^ 32 = (u64At ws i).toNat / 2 ^ 32
  | [], _, _, _, _ => rfl
  | o :: offs, ws, i, hi, hoffs => by
    show (u64At (nwFold ews (setNW ws (ConLecheX86.Prove.Env.Block.nameAt ews o) o) offs) i).toNat / 2 ^ 32 = _
    rw [hi_nwFold ews offs _ i hi (fun o' ho' => hoffs o' (List.mem_cons_of_mem _ ho'))]
    apply hi_setNW
    have := hoffs o List.mem_cons_self
    omega

/-- Bits 32..36 of the load at an even unit are kept by the fold. -/
theorem flag_nwFold (ews : List (BitVec 64)) (offs : List Nat) (ws : List (BitVec 32)) (i : Nat)
    (hi : i % 2 = 0) (hoffs : ∀ o ∈ offs, ConLecheX86.Prove.Env.Block.nameAt ews o % 2 = 0) :
    (u64At (nwFold ews ws offs) i >>> 32).toNat % 32 = (u64At ws i >>> 32).toNat % 32 := by
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
    hi_nwFold ews offs ws i hi hoffs]

/-- A name node lies at an even unit (store's `WF2.parity`): the side condition of the two `of_nwFold` forms. -/
theorem name_even {st : Store} (hwf : st.WF2) {c : Handle} {v : NodeN} (hv : st.node? c = some (.n v)) :
    c % 2 = 0 := by
  obtain ⟨ent, hent, he⟩ := ConLecheX86.Prove.Store.node?_eq_some hv
  exact hwf.parity c ent hent (by rw [he]; rfl)

/-- **DECLARATION WORDS from `EnvRep`**. -/
theorem DeclWordOK.of_rep {st : Store} {fe : EnvV} {img : StoreImg2} {e : ConLecheX86.Prove.Env.EnvImg}
    (hr : ConLecheX86.F2.Prove.Env.EnvRep st fe img e) : DeclWordOK2 st img.us := by
  intro g hg
  have hv : ∃ w, st.viewN? g = some w := by
    cases hv : st.viewN? g with
    | none =>
      have h0 : st.decodeN g = none := by rw [Store.decodeN.eq_def, hv]
      rw [h0] at hg
      cases hg
    | some w => exact ⟨w, rfl⟩
  obtain ⟨w, hw⟩ := hv
  have hn : st.node? g = some (.n w) := by
    unfold Store.viewN? at hw
    split at hw
    · rename_i v hn
      cases hw
      exact hn
    · cases hw
  have hword := (hr.word g w hn).1
  have e : ConLecheX86.F2.Prove.Env.nw img.us g = (u64At img.us (g + 4)).toNat % 2 ^ 32 := by
    show (u64At img.us (g + 4)).toNat / 2 ^ 0 % 2 ^ 32 = _
    rw [Nat.pow_zero, Nat.div_one]
  rw [← e]
  exact hword.symm

/-- **EXACT OPERATION FLAGS after the install**. -/
theorem NameFlagsX.of_nwFold {st st' : Store} {fe fe' : EnvV} {ws : List (BitVec 32)}
    (h : ConLecheX86.F2.Prove.F7.NameFlagsX st fe ws)
    (hn : st'.nodes = st.nodes) (hw : fe'.wk = fe.wk) (ews : List (BitVec 64)) (offs : List Nat)
    (hpar : ∀ (c : Handle) (v : NodeN), st.node? c = some (.n v) → c % 2 = 0)
    (hoffs : ∀ o ∈ offs, ConLecheX86.Prove.Env.Block.nameAt ews o % 2 = 0) :
    ConLecheX86.F2.Prove.F7.NameFlagsX st' fe' (nwFold ews ws offs) := by
  intro c v hv op
  have hv' : st.node? c = some (.n v) := by
    have e : st'.node? c = st.node? c := by
      show (st'.nodes[c]?).map Entry.node = (st.nodes[c]?).map Entry.node
      rw [hn]
    rw [← e]; exact hv
  have h1 := h c v hv' op
  rw [ConLecheX86.Prove.F7.natBinOpOfH?_wk hw c]
  have hc4 : ((c : Nat) + 4) % 2 = 0 := by have := hpar c v hv'; simp only [Handle] at this ⊢; omega
  rw [flag_nwFold ews offs ws (c + 4) hc4 hoffs]
  exact h1

theorem flagNumW_nwFold (ews : List (BitVec 64)) (offs : List Nat) (ws : List (BitVec 32)) (i : Nat)
    (hi : i % 2 = 0) (hoffs : ∀ o ∈ offs, ConLecheX86.Prove.Env.Block.nameAt ews o % 2 = 0) :
    ConLecheX86.Prove.F7.flagNumW (u64At (nwFold ews ws offs) i) = ConLecheX86.Prove.F7.flagNumW (u64At ws i) := by
  unfold ConLecheX86.Prove.F7.flagNumW
  rw [hi_nwFold ews offs ws i hi hoffs]

theorem NameFlagsOK.of_nwFold {st st' : Store} {wk : Wk} {ws : List (BitVec 32)}
    (h : ConLecheX86.F2.Prove.F7.NameFlagsOK st wk ws)
    (hn : st'.nodes = st.nodes) (ews : List (BitVec 64)) (offs : List Nat)
    (hpar : ∀ (c : Handle) (v : NodeN), st.node? c = some (.n v) → c % 2 = 0)
    (hoffs : ∀ o ∈ offs, ConLecheX86.Prove.Env.Block.nameAt ews o % 2 = 0) :
    ConLecheX86.F2.Prove.F7.NameFlagsOK st' wk (nwFold ews ws offs) := by
  intro n v hv
  have hv' : st.node? n = some (.n v) := by
    have e : st'.node? n = st.node? n := by
      show (st'.nodes[n]?).map Entry.node = (st.nodes[n]?).map Entry.node
      rw [hn]
    rw [← e]; exact hv
  have hf := h n v hv'
  have hn4 : ((n : Nat) + 4) % 2 = 0 := by have := hpar n v hv'; simp only [Handle] at this ⊢; omega
  have e := flagNumW_nwFold ews offs ws (n + 4) hn4 hoffs
  unfold ConLecheX86.Prove.F7.NFlagW at hf ⊢
  rw [e]
  exact hf

end ConLecheX86.F2.Prove.F11.Blk.IPfx
