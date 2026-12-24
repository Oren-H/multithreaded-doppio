import ConLecheX86.F2.Prove.Store.MkLListROC2
import ConLecheX86.F2.Prove.Store.MkLListLemmas2
import ConLecheX86.F2.Prove.Store.GenVarLemmas2
import ConLecheX86.F2.Store.GenHit2
import ConLecheX86.F2.Store.GenWay
import ConLecheX86.F2.Prove.Store.GenChunkMkLemmas2
import ConLecheX86.Prove.Store.GenVarProof
import ConLecheX86.Prove.Store.GenVarLemmas
import ConLecheX86.Prove.Store.GenLemmas
import ConLecheX86.F2.Prove.Store.GenLemmas
import ConLecheX86.Prove.Store.GenProbe
import ConLecheX86.Prove.Store.Bits
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.HotLemmas2
import ConLecheX86.Prove.F9.Words32RO
import X86WP.Loop.Tactic
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Hand.Prove.Store.HotSeq (placeOf left)

namespace ConLecheX86.F2.Prove.Store.MkLListIn
open_if_ns ConLecheX86.F2.Prove.Store.GenVar ConLecheX86.Prove.Store ConLecheX86.Prove
open ConLecheX86.F2.Prove.Store.MkLList (Args Args.v pl withWs LoopWs kid_top kidHdr r9_step cand_ok internLsC2_eq
  getD_set_ne32 getD_set_self32 u64At_set_ne32 u64At_halves bit9_or32)
open ConLecheX86.F2.Prove.Store.MkLListRO (mkLListCR mkLListCR_pre)
open ConLecheX86.Prove.Store.MkLList (lpOf n32_of_shr lpOf_take_succ pairs_getD_pack getD_map32)

set_option linter.unusedSectionVars false

variable [XHost]

/-! ## Loads from the caller's read-only cells -/

theorem ix8_addr (a idx : BitVec 64) :
    a + idx * BitVec.ofNat 64 8 = a + BitVec.ofNat 64 (4 * (2 * idx.toNat)) := by
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

/-- A read-only list of 32-bit cells around cell `j`, with the cell's address `a + 4 j`. -/
theorem w32RO_at (a : BitVec 64) (vs : List (BitVec 32)) (j : Nat) (hj : j < vs.length) :
    (a ↦₃₂ᵣ* vs) = ((a + BitVec.ofNat 64 (4 * j)) ↦₃₂ᵣ vs.getD j 0#32) ∗
      ((a ↦₃₂ᵣ* vs.take j) ∗ ((a + BitVec.ofNat 64 (4 * j) + 4#64) ↦₃₂ᵣ* vs.drop (j + 1))) := by
  rw [ConLecheX86.Prove.F9.words32RO_split a vs j hj, ConLecheX86.Prove.F9.ofNat_mul4]
  ac_rfl

/-- A read-only 64-bit cell as its two read-only 32-bit halves. -/
theorem w64RO_halves (a v : BitVec 64) :
    (a ↦₆₄ᵣ v) = ((a ↦₃₂ᵣ v.extractLsb' 0 32) ∗ ((a + 4#64) ↦₃₂ᵣ v.extractLsb' 32 32)) := by
  rw [pointsTo64RO_eq, pointsTo32RO_eq, pointsTo32RO_eq]
  have e := pointsToBytesRO_append a
    [(v.extractLsb' 0 32).extractLsb' 0 8, (v.extractLsb' 0 32).extractLsb' 8 8,
      (v.extractLsb' 0 32).extractLsb' 16 8, (v.extractLsb' 0 32).extractLsb' 24 8]
    [(v.extractLsb' 32 32).extractLsb' 0 8, (v.extractLsb' 32 32).extractLsb' 8 8,
      (v.extractLsb' 32 32).extractLsb' 16 8, (v.extractLsb' 32 32).extractLsb' 24 8]
  simp only [List.length_cons, List.length_nil, List.cons_append, List.nil_append] at e
  rw [show a + BitVec.ofNat 64 (0 + 1 + 1 + 1 + 1) = a + 4#64 by rfl] at e
  rw [← e]
  congr 1
  simp only [List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    omega

/-- A read-only list of 32-bit cells around cells `j`, `j + 1` as one read-only 64-bit cell. -/
theorem w32RO_pair (a : BitVec 64) (vs : List (BitVec 32)) (j : Nat) (hj : j + 1 < vs.length) :
    (a ↦₃₂ᵣ* vs) = ((a + BitVec.ofNat 64 (4 * j)) ↦₆₄ᵣ u64At vs j) ∗
      ((a ↦₃₂ᵣ* vs.take j) ∗ ((a + BitVec.ofNat 64 (4 * j) + 4#64 + 4#64) ↦₃₂ᵣ* vs.drop (j + 1 + 1))) := by
  have e := ConLecheX86.Prove.F9.words32RO_append a (vs.take j) (vs.drop j)
  rw [List.take_append_drop, List.length_take_of_le (by omega)] at e
  rw [e, List.drop_eq_getElem_cons (by omega : j < vs.length), List.drop_eq_getElem_cons hj,
    ConLecheX86.Prove.F9.pointsToWords32RO_cons, ConLecheX86.Prove.F9.pointsToWords32RO_cons]
  have hu : u64At vs j = vs[j + 1] ++ vs[j] := by
    unfold u64At
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : j < vs.length),
      List.getElem?_eq_getElem hj, Option.getD_some]
  rw [hu, w64RO_halves, BitVec.extractLsb'_append_eq_right, BitVec.extractLsb'_append_eq_left]
  ac_rfl

/-! ## The node of the call: its key words from the handles -/

/-- The payload words that hold two handles. -/
abbrev np (x : Args) : Nat := x.hs.length / 2

/-- The store at the placement of the call's node. -/
abbrev stP (x : Args) : Store := x.st.padTop2 x.v

theorem key_len (x : Args) : (genKeyWords x.v).length = 1 + (x.hs.length + 1) / 2 := by
  simp only [Args.v, genKeyWords, List.length_cons, gen_pairs_length, List.length_map]
  omega

theorem key_zero (x : Args) : (genKeyWords x.v).getD 0 0#64 = BitVec.ofNat 64 x.hs.length := by
  simp only [Args.v, genKeyWords, List.getD_cons_zero, List.length_map]

theorem pack_lo (a : BitVec 32) : pack a.toNat 0 = BitVec.setWidth 64 a := by
  apply BitVec.eq_of_toNat_eq
  have := a.isLt
  simp only [pack, BitVec.toNat_ofNat, BitVec.toNat_setWidth, Nat.zero_mul, Nat.add_zero]
  all_goals omega

theorem pack_u64 (us : List (BitVec 32)) (j : Nat) :
    pack (us.getD j 0#32).toNat (us.getD (j + 1) 0#32).toNat = u64At us j := by
  symm
  apply u64At_eq_packU
  · rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; rfl
  · rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; rfl
  · exact (us.getD j 0#32).isLt

/-- Key word `1 + j` (`j < k / 2`) is the 64-bit word of handles `2 j`, `2 j + 1`. -/
theorem key_pair (x : Args) {j : Nat} (hj : j < np x) :
    (genKeyWords x.v).getD (1 + j) 0#64 = u64At x.hs (2 * j) := by
  simp only [np] at hj
  rw [Nat.add_comm]
  simp only [Args.v, genKeyWords, List.getD_cons_succ]
  rw [pairs_getD_pack _ j (by simp only [List.length_map]; omega), getD_map32, getD_map32]
  exact pack_u64 x.hs (2 * j)

/-- The last key word of an odd `k`: the last handle in the low half, 0 above. -/
theorem key_odd (x : Args) (hodd : x.hs.length % 2 = 1) :
    (genKeyWords x.v).getD (1 + np x) 0#64 = BitVec.setWidth 64 (x.hs.getD (2 * np x) 0#32) := by
  rw [Nat.add_comm]
  simp only [Args.v, genKeyWords, List.getD_cons_succ]
  rw [pairs_getD_pack _ (np x) (by simp only [List.length_map, np]; omega), getD_map32, getD_map32]
  have h0 : x.hs.getD (2 * np x + 1) 0#32 = 0#32 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp only [np]; omega)]
    rfl
  rw [h0, show (0#32).toNat = 0 from rfl]
  exact pack_lo _

/-! ## The units of the node at the placement (the candidate of the model's find) -/

/-- The header word of the call's node: tag 21, F_NRES, bit 9 the `lp` of the handles. -/
def hdrW (x : Args) : BitVec 64 := BitVec.ofNat 64 (1045 + 512 * (if lpOf x.st x.hs then 1 else 0))

theorem hdrW_toNat (x : Args) : (hdrW x).toNat = 1045 + 512 * (if lpOf x.st x.hs then 1 else 0) := by
  unfold hdrW
  rw [BitVec.toNat_ofNat]
  split <;> omega

/-- The units with the pad unit, word 1 and the first `i` handles of the node at `pl x` (and the last word 0
above the handles). -/
def loopL (x : Args) : Nat → List (BitVec 32)
  | 0 => (((((x.img.us.set x.img.top 0#32).set (pl x + 2 + 2 * ((x.hs.length + 1) / 2)) 0#32).set
      (pl x + 2 + 2 * ((x.hs.length + 1) / 2) + 1) 0#32).set (pl x + 2)
        ((BitVec.ofNat 64 x.hs.length).extractLsb' 0 32)).set (pl x + 2 + 1)
          ((BitVec.ofNat 64 x.hs.length).extractLsb' 32 32))
  | i + 1 => (loopL x i).set (pl x + 4 + i) (x.hs.getD i 0#32)

/-- The units of the node at `pl x` with every word but its hash unit (unit `pl x + 1` holds 0). -/
def candL (x : Args) : List (BitVec 32) :=
  ((loopL x x.hs.length).set (pl x) ((hdrW x).extractLsb' 0 32)).set (pl x + 1) ((hdrW x).extractLsb' 32 32)

theorem loopL_ws (x : Args) (hn : x.hs.length < 2 ^ 32)
    (hroom : pl x + 2 * (2 + (x.hs.length + 1) / 2) ≤ x.img.us.length) :
    ∀ i, i ≤ x.hs.length → LoopWs x.img.us x.img.top (pl x) x.hs i (loopL x i) := by
  intro i
  induction i with
  | zero =>
    intro _
    simp only [loopL]
    exact ConLecheX86.F2.Prove.Store.MkLList.LoopWs.init (r := BitVec.ofNat 64 x.hs.length)
      (by rw [BitVec.toNat_ofNat]; omega) (by unfold pl; omega) (by unfold pl; omega) hroom
  | succ i ih =>
    intro hi
    have h := ih (by omega)
    simp only [loopL]
    exact h.step (by omega) (by unfold pl; omega) (by rw [h.len]; omega)

theorem candL_len (x : Args) (hn : x.hs.length < 2 ^ 32)
    (hroom : pl x + 2 * (2 + (x.hs.length + 1) / 2) ≤ x.img.us.length) : (candL x).length = x.img.us.length := by
  unfold candL
  simp only [List.length_set]
  exact (loopL_ws x hn hroom _ (Nat.le_refl _)).len

theorem candL_old (x : Args) (hn : x.hs.length < 2 ^ 32)
    (hroom : pl x + 2 * (2 + (x.hs.length + 1) / 2) ≤ x.img.us.length) :
    ∀ j, j < x.img.top → (candL x).getD j 0#32 = x.img.us.getD j 0#32 := by
  intro j hj
  unfold candL
  rw [getD_set_ne32 (by unfold pl; omega), getD_set_ne32 (by unfold pl; omega)]
  exact (loopL_ws x hn hroom _ (Nat.le_refl _)).old j hj

/-- The facts of the find at the placement: the store `stP x`, its image on `candL x`, the candidate. -/
structure Virt (x : Args) : Prop where
  ok : StoreImgOK2 (stP x) (withWs x.img (candL x) (pl x))
  gen : GenOKx (stP x) x.g
  pay : PayloadOK2 (stP x) (candL x)
  kids : (stP x).KidsOK x.v
  var : genVar x.v = true
  fit : x.v.fits = true
  cand : GenVar.CandOK (stP x) (candL x) (pl x) x.v
  off : genOff x.v = 0

theorem virt {x : Args} (hok : StoreImgOK2 x.st x.img) (hg : GenOKx x.st x.g) (hp : PayloadOK2 x.st x.img.us)
    (hdec : ∀ h ∈ x.hs, (x.st.decodeL h.toNat).isSome) (hn : x.hs.length < 2 ^ 32)
    (hroom : pl x + 2 * (2 + (x.hs.length + 1) / 2) ≤ x.img.limit) : Virt x := by
  have hlimw : x.img.limit = x.img.us.length := hok.limit.trans hok.arena.len.symm
  have hroom' : pl x + 2 * (2 + (x.hs.length + 1) / 2) ≤ x.img.us.length := by omega
  have hL := loopL_ws x hn hroom' _ (Nat.le_refl _)
  have hold := candL_old x hn hroom'
  have hc : placeU x.st.top x.v ≤ x.st.cap := by
    show x.st.top + x.st.top % 2 ≤ x.st.cap
    rw [← hok.top, ← hok.limit]; unfold pl at hroom; omega
  have hcp : x.img.top < pl x → (candL x).getD x.img.top 0#32 = 0#32 := by
    intro hlt
    unfold candL
    rw [getD_set_ne32 (by omega), getD_set_ne32 (by omega)]
    exact (loopL_ws x hn hroom' _ (Nat.le_refl _)).pad hlt
  refine ⟨GenChunkMk.StoreImgOK2.pad _ hok _ (candL_len x hn hroom') (fun j hj => hold j hj) hc
      (fun hp => ⟨hcp hp, by unfold pl at hroom'; omega⟩),
    GenChunkMk.GenOKx.padTop2 hg _,
    GenChunkMk.PayloadOK2.padTop2
      (GenChunkMk.PayloadOK2.of_agree hok.wf2 hp (fun j hj => hold j (by rw [hok.top]; exact hj))) _,
    Store.KidsOK_padTop2 (by
      intro u hu
      obtain ⟨h, hh, rfl⟩ := List.mem_map.1 hu
      exact hdec h hh), rfl, ?_, ?_, rfl⟩
  · show decide ((x.hs.map (·.toNat)).length < 2 ^ 32) = true
    rw [List.length_map]; exact decide_eq_true hn
  · exact cand_ok hL (by rw [hL.len]; unfold pl at hroom' ⊢; omega) (lpOf x.st x.hs) (hdrW_toNat x) rfl

/-- The candidate's tag byte is 21. -/
theorem cand_tag21 {x : Args} (hv : Virt x) : fld (hdrAt (candL x) (pl x)) 0 8 = 21 := by
  have h := cand_tag hv.cand hv.var
  rw [hv.off, Nat.mul_zero, Nat.add_zero] at h
  exact h

/-- The candidate's key word `j` is the node's. -/
theorem cand_key {x : Args} (hv : Virt x) {j : Nat} (hj : j < (genKeyWords x.v).length) :
    u64At (candL x) (pl x + 2 * (0 + 1 + j)) = (genKeyWords x.v).getD j 0#64 := by
  have h := hv.cand.key j hj
  rw [hv.off] at h
  exact h

/-! ## The probe: the slot's node lies below the call's top -/

/-- The slot's node and every key word the compare reads lie below the top of the call's store: the bound of
`cmp_bound` at `x.st` (the nodes of `stP x` are those of `x.st`). -/
theorem cmp_bound0 {x : Args} (hv : Virt x) (hwf0 : x.st.WF2) {i : Nat} (hi : i < x.g.n)
    (hs : x.g.slot i ≠ 0#64) (hh : (x.g.slot i).toNat % 2 ^ 32 = hash32 x.v)
    (htag : fld (hdrAt (candL x) (x.g.hdl i)) 0 8 = fld (hdrAt (candL x) (pl x)) 0 8) {j : Nat}
    (hj : genOff x.v + 1 + j < x.v.words)
    (h0 : j = 0 ∨ u64At (candL x) (x.g.hdl i + 2 * (genOff x.v + 1 + 0)) =
      u64At (candL x) (pl x + 2 * (genOff x.v + 1 + 0))) :
    x.g.hdl i + 2 * (genOff x.v + 1 + j) + 2 ≤ x.st.top := by
  obtain ⟨w, hw, hvw, htw, hoff, hfw, -, -, -, hkey⟩ :=
    occ_var hv.gen hv.ok.wf2 hv.ok.arena hv.pay hv.cand hv.var hi hs hh htag
  have hw0 : x.st.node? (x.g.hdl i) = some w := by rw [← Store.padTop2_node? x.st x.v]; exact hw
  have hsp : x.g.hdl i + w.units ≤ x.st.top := (GenChunkMk.gen_span2 hwf0 hw0).2
  have hsw := ConLecheX86.Prove.Store.GenVar.var_span hvw
  have huw := var_units hvw
  rcases h0 with rfl | h0
  · have := ConLecheX86.Prove.Store.GenVar.var_klen_pos hvw
    omega
  · have hl0 : (genKeyWords w).getD 0 0#64 = (genKeyWords x.v).getD 0 0#64 := by
      rw [← hkey 0 (ConLecheX86.Prove.Store.GenVar.var_klen_pos hvw), ← hv.cand.key 0 (ConLecheX86.Prove.Store.GenVar.var_klen_pos hv.var), hoff]
      exact h0
    have := ConLecheX86.Prove.Store.GenVar.var_words_of_len hv.var hvw htw hv.fit hfw hl0
    omega

/-- The slot's node lies below the call's top (its first two words at least). -/
theorem node_below {x : Args} (hv : Virt x) (hwf0 : x.st.WF2) (hg0 : GenOKx x.st x.g) {i : Nat} (hi : i < x.g.n)
    (hs : x.g.slot i ≠ 0#64) : 2 ≤ x.g.hdl i ∧ x.g.hdl i + 4 ≤ x.st.top ∧ x.g.hdl i < 2 ^ 32 := by
  obtain ⟨w, hw, hin, h1, h2, h3, h4, -⟩ := hg0.occupied2 hwf0 hi hs
  have := gen_two_le_words w
  omega

/-- The units from the entry's two stores to a hit or a miss: the pad unit 0 at the old top, the count of the search behind
it. -/
abbrev padL (x : Args) (n : Nat) : List (BitVec 32) := (x.img.us.set x.img.top 0#32).set (x.img.top + 1) (left n)

theorem padL_len (x : Args) (n : Nat) : (padL x n).length = x.img.us.length := by
  simp only [padL, List.length_set]

theorem padL_old (x : Args) (n : Nat) {j : Nat} (hj : j < x.img.top) : (padL x n).getD j 0#32 = x.img.us.getD j 0#32 := by
  rw [getD_set_ne32 (by omega), getD_set_ne32 (by omega)]

/-- Units below the call's top read the same in memory (the pad written) and in `candL x`. -/
theorem mem_cand {x : Args} {n : Nat} (hn : x.hs.length < 2 ^ 32)
    (hroom : pl x + 2 * (2 + (x.hs.length + 1) / 2) ≤ x.img.us.length) {j : Nat} (hj : j < x.img.top) :
    (padL x n).getD j 0#32 = (candL x).getD j 0#32 := by
  rw [padL_old x n hj, candL_old x hn hroom j hj]

theorem mem_cand64 {x : Args} {n : Nat} (hn : x.hs.length < 2 ^ 32)
    (hroom : pl x + 2 * (2 + (x.hs.length + 1) / 2) ≤ x.img.us.length) {j : Nat} (hj : j + 1 < x.img.top) :
    u64At (padL x n) j = u64At (candL x) j := by
  have h1 := mem_cand (n := n) hn hroom (by omega : j + 1 < x.img.top)
  have h2 := mem_cand (n := n) hn hroom (by omega : j < x.img.top)
  unfold u64At
  exact congr (congrArg HAppend.hAppend h1) h2

/-! ## The cut table -/

/-- The image during the search after `n` steps: the old top's unit 0, the count behind it, the top word unchanged. -/
abbrev padImg (x : Args) (n : Nat) : StoreImg2 := { x.img with us := padL x n }

/-- The fold over the first `j` key words, begun at the number of the home of step `d`. -/
def wfold (x : Args) (d j : Nat) : BitVec 64 := ((genKeyWords x.v).take j).foldl foldW (BitVec.ofNat 64 (placeOf d))

inductive Cut
  | entry | hash (j : Nat) | hodd | hashed
  | chk (d : Nat) | next (d : Nat) | tag (d : Nat) | cmp (d j : Nat) | codd (d : Nat)
  | look (d : Nat) | two (d j : Nat) | fodd (d : Nat) | fall (d : Nat)
  | miss (d : Nat) | mcp (j : Nat) (L : List (BitVec 32)) | modd (L : List (BitVec 32))
  | mflags (L : List (BitVec 32)) | mor (i : Nat) (L : List (BitVec 32)) | mhdr (L : List (BitVec 32))

/-- What holds at every cut after the entry: the call's frame, the two tests passed, the facts of the call. -/
def Base (x : Args) (t s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
  RdOK s.regs.rsp.toBitVec 8 ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.rsi.toBitVec.toNat = x.hs.length ∧
  GenImgsOK2 x.st x.img x.g ∧ (∀ h ∈ x.hs, (x.st.decodeL h.toNat).isSome) ∧
  StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ GenAcc x.g ∧
  RdOK t.regs.rdi.toBitVec (4 * x.hs.length) ∧
  x.hs.length < 2 ^ 32 ∧ pl x + 2 * (2 + (x.hs.length + 1) / 2) ≤ x.img.limit

/-- The slot of probe step `d`. -/
abbrev slotAt (x : Args) (d : Nat) : Nat := x.g.way x.v d

/-- At probe step `d`: the table base, the hash, the slot's byte offset, every earlier slot another node's. -/
def PBase (x : Args) (t : MachineData) (d : Nat) (s : MachineData) : Prop :=
  Base x t s ∧ s.regs.r8.toBitVec = x.g.base ∧ s.regs.r10.toBitVec = BitVec.ofNat 64 (hash32 x.v) ∧
  s.regs.rax.toBitVec.toNat = 8 * slotAt x d ∧ d < x.g.seqLen ∧
  ∀ e, e < d → x.g.slot (slotAt x e) ≠ 0#64 ∧ (stP x).node? (x.g.hdl (slotAt x e)) ≠ some x.v

/-- On the way to the home that step `d` begins: `PBase` without the slot's offset. -/
def WBase (x : Args) (t : MachineData) (d : Nat) (s : MachineData) : Prop :=
  Base x t s ∧ s.regs.r8.toBitVec = x.g.base ∧ s.regs.r10.toBitVec = BitVec.ofNat 64 (hash32 x.v) ∧
  0 < d ∧ d % 8 = 0 ∧ d < 528 ∧ d < x.g.seqLen ∧
  ∀ e, e < d → x.g.slot (slotAt x e) ≠ 0#64 ∧ (stP x).node? (x.g.hdl (slotAt x e)) ≠ some x.v

/-- The compare at step `d`: the slot holds a node of the hash whose tag is 21, `r11` its address, and its key
words `0 .. j` are the call's. -/
def CBase (x : Args) (t : MachineData) (d j : Nat) (s : MachineData) : Prop :=
  PBase x t d s ∧ x.g.slot (slotAt x d) ≠ 0#64 ∧ (x.g.slot (slotAt x d)).toNat % 2 ^ 32 = hash32 x.v ∧
  fld (hdrAt (candL x) (x.g.hdl (slotAt x d))) 0 8 = fld (hdrAt (candL x) (pl x)) 0 8 ∧
  s.regs.r11.toBitVec = t.regs.r15.toBitVec + BitVec.ofNat 64 (x.g.hdl (slotAt x d)) * 4#64 ∧
  s.regs.r9.toBitVec.toNat = np x ∧ s.regs.rcx.toBitVec.toNat = j ∧
  ∀ i, i < 1 + j → u64At (candL x) (x.g.hdl (slotAt x d) + 2 * (genOff x.v + 1 + i)) =
    u64At (candL x) (pl x + 2 * (genOff x.v + 1 + i))

structure PayWs (us : List (BitVec 32)) (c0 p : Nat) (hs : List (BitVec 32)) (i : Nat) (L : List (BitVec 32)) :
    Prop where
  len : L.length = us.length
  old : ∀ j, j < c0 → L.getD j 0#32 = us.getD j 0#32
  pad : c0 < p → L.getD c0 0#32 = 0#32
  w1 : u64At L (p + 2) = BitVec.ofNat 64 hs.length
  pay : ∀ j, j < i → j < hs.length → L.getD (p + 4 + j) 0#32 = hs.getD j 0#32

/-- At the miss: the probe of step `d` met an empty slot after slots of other nodes, the count is below the limit,
`r11` is the node's address. -/
def MBase (x : Args) (t : MachineData) (d : Nat) (s : MachineData) : Prop :=
  Base x t s ∧ s.regs.r8.toBitVec = x.g.base ∧ s.regs.r10.toBitVec = BitVec.ofNat 64 (hash32 x.v) ∧
  s.regs.rax.toBitVec.toNat = 8 * slotAt x d ∧ d < x.g.seqLen ∧ x.g.slot (slotAt x d) = 0#64 ∧
  (∀ e, e < d → x.g.slot (slotAt x e) ≠ 0#64 ∧ (stP x).node? (x.g.hdl (slotAt x e)) ≠ some x.v) ∧
  x.g.count < x.g.limit ∧
  s.regs.r11.toBitVec = t.regs.r15.toBitVec + BitVec.ofNat 64 (pl x) * 4#64

/-- The memory from the entry's stores to a hit, after `n` steps: the call's store with the pad unit and the count, T_GEN,
the caller's cells. -/
def LkMem (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) (n : Nat) : DataMem → Prop :=
  SepProp.Satisfies ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
    ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec (padImg x n) ∗ GenCells t.regs.r14.toBitVec x.g ∗
      (t.regs.rdi.toBitVec ↦₃₂ᵣ* x.hs)) ∗ R))

/-- The memory of the miss path: the units `L`, the top at the placement, the count one more. -/
def MMem (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) (L : List (BitVec 32)) : DataMem → Prop :=
  SepProp.Satisfies ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
    ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec (withWs x.img L (pl x)) ∗
      GenCells t.regs.r14.toBitVec { x.g with count := x.g.count + 1 } ∗
      (t.regs.rdi.toBitVec ↦₃₂ᵣ* x.hs)) ∗ R))

/-- The base of the measure at probe step `d`. -/
abbrev pm (x : Args) (d : Nat) : Nat := 2 ^ 40 * (x.g.seqLen - d)

/-- The steps that the count in memory has seen. -/
def Cut.cnt : Cut → Nat
  | .chk d | .next d | .tag d | .cmp d _ | .codd d | .look d | .two d _ | .fodd d | .fall d | .miss d => d
  | _ => 0

def cuts (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab
    | .entry => "st_mk_llist" | .hash _ => "st_mk_llist__hash" | .hodd => "st_mk_llist__hodd"
    | .hashed => "st_mk_llist__hashed" | .chk _ => "st_mk_llist__chk" | .next _ => "st_mk_llist__next"
    | .tag _ => "st_mk_llist__tag" | .cmp _ _ => "st_mk_llist__cmp" | .codd _ => "st_mk_llist__codd"
    | .look _ => "st_mk_llist__look" | .two _ _ => "st_mk_llist__two" | .fodd _ => "st_mk_llist__fodd"
    | .fall _ => "st_mk_llist__fall"
    | .miss _ => "st_mk_llist__miss" | .mcp _ _ => "st_mk_llist__mcp" | .modd _ => "st_mk_llist__modd"
    | .mflags _ => "st_mk_llist__mflags" | .mor _ _ => "st_mk_llist__mor" | .mhdr _ => "st_mk_llist__mhdr"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rdi = t.regs.rdi ∧ mkLListCR.args x s.noMem ∧ mkLListCR.acc x s.noMem ∧ RdOK s.regs.rsp.toBitVec 8
    | .hash j => fun s => Base x t s ∧ s.regs.rcx.toBitVec.toNat = j ∧ j < np x ∧
        s.regs.rax.toBitVec = GenVar.hpart x.v (1 + j) ∧ s.regs.r10.toBitVec = 11400714819323198485#64 ∧
        s.regs.r8.toBitVec.toNat = np x
    | .hodd => fun s => Base x t s ∧ s.regs.rcx.toBitVec.toNat = np x ∧
        s.regs.rax.toBitVec = GenVar.hpart x.v (1 + np x) ∧ s.regs.r10.toBitVec = 11400714819323198485#64
    | .hashed => fun s => Base x t s ∧ s.regs.rax.toBitVec = genH64 x.v
    | .chk d => fun s => PBase x t d s ∧ s.regs.r11.toBitVec = x.g.slot (slotAt x d) ∧
        (x.g.slot (slotAt x d)).toNat % 2 ^ 32 ≠ hash32 x.v
    | .next d => fun s => PBase x t d s ∧ x.g.slot (slotAt x d) ≠ 0#64 ∧
        (stP x).node? (x.g.hdl (slotAt x d)) ≠ some x.v
    | .tag d => fun s => PBase x t d s ∧ s.regs.r11.toBitVec = x.g.slot (slotAt x d) ∧
        (x.g.slot (slotAt x d)).toNat % 2 ^ 32 = hash32 x.v
    | .cmp d j => fun s => CBase x t d j s ∧ j < np x
    | .codd d => fun s => CBase x t d (np x) s
    | .look d => fun s => PBase x t d s
    | .two d j => fun s => WBase x t d s ∧ s.regs.rcx.toBitVec.toNat = j ∧ j < np x ∧
        s.regs.rax.toBitVec = wfold x d (1 + j) ∧ s.regs.r11.toBitVec.toNat = np x
    | .fodd d => fun s => WBase x t d s ∧ s.regs.rcx.toBitVec.toNat = np x ∧ s.regs.rax.toBitVec = wfold x d (1 + np x)
    | .fall d => fun s => WBase x t d s ∧ s.regs.rax.toBitVec = (wayWords x.v).foldl foldW (BitVec.ofNat 64 (placeOf d))
    | .miss d => fun s => PBase x t d s ∧ x.g.slot (slotAt x d) = 0#64
    | .mcp j L => fun s => (∃ d, MBase x t d s) ∧ s.regs.rcx.toBitVec.toNat = j ∧ j < np x ∧
        s.regs.r9.toBitVec.toNat = np x ∧ PayWs x.img.us x.img.top (pl x) x.hs (2 * j) L
    | .modd L => fun s => (∃ d, MBase x t d s) ∧ s.regs.rcx.toBitVec.toNat = np x ∧
        PayWs x.img.us x.img.top (pl x) x.hs (2 * np x) L
    | .mflags L => fun s => (∃ d, MBase x t d s) ∧ LoopWs x.img.us x.img.top (pl x) x.hs x.hs.length L
    | .mor i L => fun s => (∃ d, MBase x t d s) ∧ LoopWs x.img.us x.img.top (pl x) x.hs x.hs.length L ∧
        s.regs.rcx.toBitVec.toNat = i ∧ i < x.hs.length ∧
        s.regs.rdx.toBitVec.toNat.testBit 9 = lpOf x.st (x.hs.take i)
    | .mhdr L => fun s => (∃ d, MBase x t d s) ∧ LoopWs x.img.us x.img.top (pl x) x.hs x.hs.length L ∧
        s.regs.rdx.toBitVec.toNat.testBit 9 = lpOf x.st x.hs
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (mkLListCR.pre x t.noMem ∗ R))
    | .hash _ | .hodd | .hashed => fun _ => LkMem x R ra t 0
    | .chk d | .next d | .tag d | .cmp d _ | .codd d | .look d | .two d _ | .fodd d | .fall d | .miss d => fun _ =>
        LkMem x R ra t d
    | .mcp _ L | .modd L | .mflags L | .mor _ L | .mhdr L => fun _ => MMem x R ra t L
  meas
    | .entry => fun _ => 2 ^ 128
    | .hash j => fun _ => 2 ^ 120 + (np x - j)
    | .hodd => fun _ => 2 ^ 119
    | .hashed => fun _ => 2 ^ 118
    | .chk d => fun _ => pm x d + 2 ^ 38
    | .next d => fun _ => pm x d + 1
    | .tag d => fun _ => pm x d + 2 ^ 38
    | .cmp d j => fun _ => pm x d + 3 + (np x - j)
    | .codd d => fun _ => pm x d + 2
    | .two d j => fun _ => pm x d + 2 ^ 39 + 2 ^ 38 + (np x - j)
    | .fodd d => fun _ => pm x d + 2 ^ 39 + 2
    | .fall d => fun _ => pm x d + 2 ^ 39 + 1
    | .look d => fun _ => pm x d + 2 ^ 39
    | .miss _ => fun _ => 2 ^ 37
    | .mcp j _ => fun _ => 2 ^ 36 + (np x - j)
    | .modd _ => fun _ => 2 ^ 35
    | .mflags _ => fun _ => 2 ^ 34
    | .mor i _ => fun _ => x.hs.length - i + 1
    | .mhdr _ => fun _ => 0

/-! ## The cuts' pres and memories, by `rfl` (for `xcutm`, which leaves the cut table folded) -/

section
variable (x : Args) (R : SepProp) (ra : Int64) (t s : MachineData) (m : DataMem)

theorem cuts_pre_hash (j : Nat) : (cuts x R ra t).pre (.hash j) s = (Base x t s ∧ s.regs.rcx.toBitVec.toNat = j ∧
    j < np x ∧ s.regs.rax.toBitVec = GenVar.hpart x.v (1 + j) ∧ s.regs.r10.toBitVec = 11400714819323198485#64 ∧
    s.regs.r8.toBitVec.toNat = np x) := rfl

theorem cuts_pre_hodd : (cuts x R ra t).pre .hodd s = (Base x t s ∧ s.regs.rcx.toBitVec.toNat = np x ∧
    s.regs.rax.toBitVec = GenVar.hpart x.v (1 + np x) ∧ s.regs.r10.toBitVec = 11400714819323198485#64) := rfl

theorem cuts_pre_hashed : (cuts x R ra t).pre .hashed s = (Base x t s ∧ s.regs.rax.toBitVec = genH64 x.v) := rfl

theorem cuts_pre_chk (d : Nat) : (cuts x R ra t).pre (.chk d) s = (PBase x t d s ∧
    s.regs.r11.toBitVec = x.g.slot (slotAt x d) ∧ (x.g.slot (slotAt x d)).toNat % 2 ^ 32 ≠ hash32 x.v) := rfl

theorem cuts_pre_tag (d : Nat) : (cuts x R ra t).pre (.tag d) s = (PBase x t d s ∧
    s.regs.r11.toBitVec = x.g.slot (slotAt x d) ∧ (x.g.slot (slotAt x d)).toNat % 2 ^ 32 = hash32 x.v) := rfl

/-- The memory of every cut from the hash to the miss block. -/
theorem cuts_mem_lk (c : Cut)
    (hc : (∃ j, c = .hash j) ∨ c = .hodd ∨ c = .hashed ∨ (∃ d, c = .chk d) ∨ (∃ d, c = .next d) ∨
      (∃ d, c = .tag d) ∨ (∃ d j, c = .cmp d j) ∨ (∃ d, c = .codd d) ∨ (∃ d, c = .miss d)) :
    (cuts x R ra t).mem c s m = LkMem x R ra t c.cnt m := by
  rcases hc with ⟨j, rfl⟩ | rfl | rfl | ⟨d, rfl⟩ | ⟨d, rfl⟩ | ⟨d, rfl⟩ | ⟨d, j, rfl⟩ | ⟨d, rfl⟩ | ⟨d, rfl⟩ <;> rfl

end

/-! ## The fold for the next home -/

omit [XHost] in
theorem HCK_lit : (18446744072069020081#64 : BitVec 64) = HCK := by decide

omit [XHost] in
/-- One key word more: `addq; imulq $-1640531535; movq; shrq $32; xorq`. -/
theorem wfold_succ (x : Args) (d : Nat) {j : Nat} (hj : j < (genKeyWords x.v).length) :
    foldW (wfold x d j) ((genKeyWords x.v).getD j 0#64) = wfold x d (j + 1) := (fold_take_succ hj _).symm

omit [XHost] in
/-- All key words. -/
theorem wfold_full (x : Args) (d : Nat) :
    wfold x d (genKeyWords x.v).length = (wayWords x.v).foldl foldW (BitVec.ofNat 64 (placeOf d)) := by
  unfold wfold
  rw [List.take_length]
  rfl

/-- The fold's first word: the number of the handles. -/
theorem wfold_one (x : Args) (d : Nat) : foldW (BitVec.ofNat 64 (placeOf d)) (BitVec.ofNat 64 x.hs.length) = wfold x d 1 := by
  have h := wfold_succ x d (j := 0) (by rw [key_len]; omega)
  rw [key_zero] at h
  exact h

omit [XHost] in
/-- `rax` at the first look: the byte offset of the home slot. -/
theorem way0_ok {v : Node} {g : GenImg} (h3 : 3 ≤ g.flg) (h1 : g.flg ≤ g.lg) (h2 : g.lg ≤ 31) :
    genH64 v >>>
      ((BitVec.extractLsb' 0 8 (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 8
        (BitVec.ofNat 64 (61 - g.flg)))))).toNat &&& 63) &&& 18446744073709551608#64 =
      BitVec.ofNat 64 (8 * g.way v 0) := by
  rw [shamt8 (by omega) (by omega)]
  apply BitVec.eq_of_toNat_eq
  rw [GenImg.first_step h1 h2 v, BitVec.toNat_ofNat]
  have hh := g.way_lt v 0
  have hn : g.n ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) h2
  omega

omit [XHost] in
/-- `rax` at the first look of a further home: the fold times `HC`, its high bits. -/
theorem wayd_ok {v : Node} {g : GenImg} (h1 : 3 ≤ g.lg) (h2 : g.lg ≤ 31) {d : Nat} {w : BitVec 64} (h0 : 0 < d)
    (h16 : d % 8 = 0) (hd : d < 528) (hw : w = (wayWords v).foldl foldW (BitVec.ofNat 64 (placeOf d))) :
    ∃ r, (w * 11400714819323198485#64) >>>
      ((BitVec.extractLsb' 0 8 (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 8
        (BitVec.ofNat 64 (61 - g.lg)))))).toNat &&& 63) &&& 18446744073709551608#64 = r ∧ r.toNat = 8 * g.way v d := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  refine ⟨_, rfl, ?_⟩
  rw [shamt8 (by omega) (by omega), BitVec.mul_comm]
  exact GenImg.far_step h1 h2 hw h16 hd

/-- The maker meets the read-only contract when the regions of its cuts hold. -/
theorem meets_of_regions (h : ∀ x R ra t, mkLListCR.args x t.noMem → mkLListCR.acc x t.noMem →
    ∀ i, (cuts x R ra t).Region (mkLListCR.Outcome 0 x R ra t) i) :
    mkLListCR.Meets 0 (Kraken.Labels.label! "st_mk_llist") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label (fun i => h x R ra t hargs hacc i)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, rfl, hargs, hacc,
      hstk.ret (by decide)⟩ hmem

/-- An end at `cl_exhausted`: the contract's end, the caller's frame unchanged. -/
theorem mk_exh {x : Args} {R : SepProp} {ra : Int64} {t st : MachineData} {A C : SepProp}
    (hsp : st.regs.rsp = t.regs.rsp) (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15)
    (hdf : st.df = false) (hkept : Kept t st) (hm : st.dmem ⊨ A ∗ (C ∗ R)) :
    mkLListCR.Outcome 0 x R ra t ⟨st, Kraken.Labels.label! "cl_exhausted"⟩ := by
  refine Or.inr ⟨MakerEnds.of_exh hsp h14 h15 hdf hkept, ?_⟩
  rw [← SepProp.sepConj_assoc] at hm
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) hm

/-- A return: what the contract's outcome asks, from the result and the memory. -/
theorem mk_ret {x : Args} {R : SepProp} {ra : Int64} {t st : MachineData} (st' : Store) (img' : StoreImg2)
    (g' : GenImg) (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : x.st.internLsC2 (x.hs.map (·.toNat)) = some (st.regs.rax.toBitVec.toNat, st') ∧
      StoreImgOK2 st' img' ∧ GenOKx st' g' ∧ PayloadOK2 st' img'.us ∧ Grow2 x.img img' ∧ g'.base = x.g.base ∧
      g'.lg = x.g.lg ∧ Pad02 x.img img' (placeU x.img.top x.v))
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ GenCells t.regs.r14.toBitVec g' ∗
        (t.regs.rdi.toBitVec ↦₃₂ᵣ* x.hs)) ∗ R)) :
    mkLListCR.Outcome 0 x R ra t ⟨st, ra⟩ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h9⟩ := hres
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by omega)
  simp only [mkLListCR, GenMadePost2, BitVec.sub_zero, memRegion_zero, SepProp.emp_sepConj]
  refine SepProp.Satisfies.mono
    (SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.sepConj_mono_left ?_)) hm
  rw [← SepProp.sepConj_assoc]
  refine SepProp.sepConj_mono_left ?_
  exact Entails.sepExists_right st' (Entails.sepExists_right img' (Entails.sepExists_right g'
    (SepProp.pure_intro ⟨h1, h2, h3, h4, h5, h6, h7, fun w hw => absurd hw (by simp), h9⟩)))

end ConLecheX86.F2.Prove.Store.MkLListIn
