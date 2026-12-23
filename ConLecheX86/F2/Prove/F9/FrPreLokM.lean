import ConLecheX86.F2.Prove.F9.FrPreLCellsM
import ConLecheX86.Prove.F9.FrPreLokM
import ConLecheX86.F2.Prove.F1.PgView

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store
open ConLecheX86.F2.Model.Layout
open ConLecheX86.Prove.F1.PgView (LImg LCells LCellsC LCellsC_def LOKc LAccC)
open ConLecheX86.Prove.F1.Decl (DeclImg)
open ConLecheX86.Prove.F0.Layout (at' cellsAt)
open ConLecheX86.F2.Prove.F0.LayoutMap
open ConLecheX86.Prove.F9.FrPreLCells (toNat_at)
open ConLecheX86.F2.Prove.F9.FrPreLCellsM (wiOf ownCells own_lcells lacc_wiOf c_xstk c_ord c_ind c_ind0 pbuf8 ord8
  wiOf_xB wiOf_xlim wiOf_ob wiOf_ow_length wiOf_IAb areaOf)

namespace ConLecheX86.F2.Prove.F9.FrPreLokM

/-! ## The map's STRBUF size -/

theorem c_str_le {M : LMap} {L : Nat} (hM : M.Is L) : M.cStrbuf ≤ 2 ^ 28 := by
  rcases hM with ⟨rfl, -⟩ | ⟨rfl, -, -⟩
  · show C_STRBUF ≤ 2 ^ 28
    decide
  · show C_STRBUF_SM ≤ 2 ^ 28
    decide

/-! ## The cells -/

/-- The word `S_STRBUF_BYTES` with the map's STRBUF size (written by `entry_layout`). -/
def strWords (M : LMap) : List (Nat × BitVec 64) := [(S_STRBUF_BYTES, BitVec.ofNat 64 M.cStrbuf)]

def ownCellsC (M : LMap) (W : BitVec 64) : SepProp := ownCells M W ∗ cellsAt W (strWords M)

variable [XHost]

omit [XHost] in
theorem own_lcellsC {M : LMap} {L : Nat} (hM : M.Is L) (W : BitVec 64) (d : DeclImg)
    (hW : W.toNat + M.endB ≤ 2 ^ 64) : ownCellsC M W ⊢ LCellsC M.cStrbuf W (wiOf M W d) := by
  rw [ownCellsC, LCellsC_def]
  refine sepConj_mono (own_lcells hM W d hW) ?_
  simp only [strWords, cellsAt, sepConj_emp, S_STRBUF_BYTES]
  exact entails_refl _

/-! ## The image's facts -/

omit [XHost] in
theorem area_ok {M : LMap} {L : Nat} (hM : M.Is L) (W : BitVec 64) (w : Nat) (h : W.toNat + w + M.cPbuf < 2 ^ 64) :
    (areaOf M W w).OK := by
  refine ⟨Nat.zero_le _, ?_⟩
  show (at' W w).toNat + 8 * (List.replicate (M.cPbuf / 8) 0#64).length < 2 ^ 64
  rw [List.length_replicate, pbuf8 hM, toNat_at (by omega)]
  omega

omit [XHost] in
theorem pbuf_lt {M : LMap} {L : Nat} (hM : M.Is L) :
    M.listbuf + M.cPbuf < M.endB ∧ M.indbuf + M.cPbuf < M.endB ∧ M.rulebuf + M.cPbuf < M.endB := by
  have hE := hM.small_le_endB
  rcases hM with ⟨rfl, -⟩ | ⟨rfl, -, -⟩
  · show W_LISTBUF + C_PBUF < W_END ∧ W_INDBUF + C_PBUF < W_END ∧ W_RULEBUF + C_PBUF < W_END
    exact ⟨by decide, by decide, by decide⟩
  · show W_LISTBUF_SM + C_PBUF_SM < (small L).endB ∧ W_INDBUF_SM + C_PBUF_SM < (small L).endB ∧
      W_RULEBUF_SM + C_PBUF_SM < (small L).endB
    have h1 : W_LISTBUF_SM + C_PBUF_SM < W_SMALL_MIN := by decide
    have h2 : W_INDBUF_SM + C_PBUF_SM < W_SMALL_MIN := by decide
    have h3 : W_RULEBUF_SM + C_PBUF_SM < W_SMALL_MIN := by decide
    exact ⟨by omega, by omega, by omega⟩

omit [XHost] in
theorem pbuf32 {M : LMap} {L : Nat} (hM : M.Is L) : M.cPbuf / 8 < 2 ^ 32 := by
  rcases hM with ⟨rfl, -⟩ | ⟨rfl, -, -⟩
  · show C_PBUF / 8 < 2 ^ 32
    decide
  · show C_PBUF_SM / 8 < 2 ^ 32
    decide

omit [XHost] in
theorem lok_wiOfC {M : LMap} {L : Nat} (hM : M.Is L) (W : BitVec 64) (d : DeclImg)
    (hW : W.toNat + M.endB ≤ 2 ^ 64)
    (hbb : d.bb.toNat + 8 * d.bcap < 2 ^ 64) (hdb : d.db.toNat + 32 * d.cap < 2 ^ 64)
    (hdcap : d.cap < 2 ^ 32) {st : Store} {p : PState}
    (hs : startMF2 st = .ok p) (hlit : LitResOK p.st 0#64) : LOKc M.cStrbuf p (wiOf M W d) where
  lit := hlit
  lr := rfl
  areas := by
    have ⟨h1, h2, h3⟩ := pbuf_lt hM
    exact ⟨area_ok hM W M.listbuf (by omega), area_ok hM W M.indbuf (by omega),
      area_ok hM W M.rulebuf (by omega)⟩
  sbuf := by
    show (List.replicate M.cStrbuf 0#8).length = M.cStrbuf
    rw [List.length_replicate]
  cap28 := c_str_le hM
  xle := by
    have h1 := c_xstk hM
    rw [wiOf_xlim, wiOf_xB, toNat_at (by omega), toNat_at (by omega)]
    omega
  ord := by
    have h1 := c_ord hM
    rw [wiOf_ob, wiOf_ow_length, ord8 hM, toNat_at (by omega)]
    omega
  lw32 := by
    show (List.replicate (M.cPbuf / 8) 0#64).length < 2 ^ 32
    rw [List.length_replicate]
    exact pbuf32 hM
  nn0 := ConLecheX86.F2.Prove.F1.PgView.startM_names hs
  ib0 := by
    have h1 := c_ind hM
    have h0 := c_ind0 hM
    rw [wiOf_IAb, toNat_at (by omega)]
    omega
  bb64 := hbb
  db64 := hdb
  dcap32 := hdcap

end ConLecheX86.F2.Prove.F9.FrPreLokM
