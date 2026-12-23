import ConLecheX86.F2.Prove.Walk.GoPBase
import ConLecheX86.F2.Store.WordsAt2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.Walk
open ConLecheX86.Prove.Walk.GoP

namespace ConLecheX86.F2.Prove.Walk.GoP
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk

open ConLecheX86.F2.Prove.Walk.GoCode

/-- The ghost of a re-entry: the same arguments, live prefix `j`, value `E`, generation `g` and area `ws`,
memo flag `mi`; the cell 3840 holds `kd48 j d` (set by the head at the depth `d`). -/
def rex {V : Tables2} (x : GoMArgs V) (j d : Nat) (E : Expr) (g : BitVec 32) (ws : List (BitVec 64)) (mi : Bool) :
    GoMArgs V :=
  { st := x.st, img := x.img, vi := x.vi, As := x.As, vs := x.vs, top := x.top, k := j, E := E, ws := ws,
    wbase := x.wbase, gen := g, lim := x.lim, mi := mi, c48 := kd48 j d, q := x.q }

variable [XHost]

/-- The arguments of a re-entry (either walk), at the call's entry `u` (depth in `u.rbp`). -/
theorem re_args {V : Tables2} {dm dd' : Nat} {x : GoMArgs V} (memo : Bool) (hx : XOK dm x)
    (hok : StoreImgOK2 x.st x.img) (hvok : V.ok x.st x.img x.vi) (hAD : ArgsDec x.st x.args x.As)
    {j : Nat} (hj : j ≤ x.vs.length) (hj16 : memo = true → KOK x.vs.length j) {E : Expr} {g : BitVec 32}
    {ws : List (BitVec 64)} {mi : Bool} (hmi : memo = true → mi = true)
    (hmemo : mi = true → MemoInv x.q x.args x.vs.length x.st g ws) (hwl : ws.length = aWords) (hsl : StampsLe g ws)
    {u : MachineData}
    (hdi : u.regs.rdi.toBitVec.toNat < 2 ^ 32) (hdec : x.st.decodeE u.regs.rdi.toBitVec.toNat = some E)
    (hbp : u.regs.rbp.toBitVec.toNat < satLbr)
    (hcut : lbrCut x.st u.regs.rdi.toBitVec.toNat u.regs.rbp.toBitVec.toNat = false)
    (hst : x.lim.toNat ≤ u.regs.rsp.toBitVec.toNat → u.regs.rsp.toBitVec.toNat + 48 + dm ≤ dd' + x.lim.toNat)
    {d : Nat} (hd : u.regs.rbp.toBitVec.toNat = d)
    (h13 : memo = true → u.regs.r13.toBitVec = BitVec.setWidth 64 g) :
    (goMC V dm memo dd').args (rex x j d E g ws mi) u := by
  dsimp only [goMC, rex]
  exact ⟨hok, hvok, hAD, hj, hj16, fun _ => by rw [hd], hx.top, hdi, hdec, hbp, hcut, hwl, hx.wb, hmi, hmemo, hsl, hx.lim,
    hst, h13, RestOK.of_none hx.q _ _ _ _⟩

omit [XHost] in
/-- The re-entry's frame folded back: the word of the pushed `r13`, the room below it and the two pushed words. -/
theorem re3_fold {r : BitVec 64} {dd : Nat} (h24 : 24 ≤ dd) (hdd : dd < 2 ^ 64) (c c2 : BitVec 64) :
    memRegion r 8 ∗ memRegion (r - BitVec.ofNat 64 (dd - 24)) (dd - 24) ∗ ((r + 8#64) ↦₆₄ c) ∗
      ((r + 16#64) ↦₆₄ c2) ⊢ memRegion (r + 24#64 - BitVec.ofNat 64 dd) dd := by
  have e1 : r + 8#64 - BitVec.ofNat 64 8 = r := by bv_omega
  have e2 : r - BitVec.ofNat 64 (dd - 16 - 8) = r - BitVec.ofNat 64 (dd - 24) := by
    rw [show dd - 16 - 8 = dd - 24 by omega]
  have hs := region_top_split (r := r + 8#64) (d := dd - 16) (n := 8) (by omega) (by omega)
  rw [e1, e2, show dd - 16 - 8 = dd - 24 by omega] at hs
  have f2 := re_fold (r := r + 8#64) (dd := dd - 8) (by omega) (by omega) c
  rw [show dd - 8 - 8 = dd - 16 by omega, show r + 8#64 + 8#64 = r + 16#64 by bv_omega] at f2
  have f3 := re_fold (r := r + 16#64) (dd := dd) (by omega) hdd c2
  rw [show r + 16#64 + 8#64 = r + 24#64 by bv_omega] at f3
  rw [← sepConj_assoc, ← hs, sepConj_comm ((r + 8#64) ↦₆₄ c), sepConj_left_comm (memRegion _ _),
    sepConj_comm (memRegion _ _) ((r + 8#64) ↦₆₄ c)]
  exact entails_trans (sepConj_mono_right f2) f3

/-- **A return of the bvar arm after a re-entry**: the word of the pushed `r13` (any value), the pushed cell and
`k`, and the room below them folded back. -/
theorem ret_re {V : Tables2} {dm dd : Nat} (hdd : dd < 2 ^ 64) (h24 : 24 ≤ dd) {x : GoMArgs V} {R : SepProp}
    {ra : Int64} {t st : MachineData} (y : Mid V) {r c c2 v : BitVec 64} (hr : t.regs.rsp.toBitVec = r + 24#64)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hrun : instRevGoF2 memoNever x.args x.vs.length x.k t.regs.rdi.toBitVec.toNat t.regs.rbp.toBitVec.toNat
        { st := x.st } = some (st.regs.rax.toBitVec.toNat, { st := y.st }))
    (hy : MidOK x t.regs.r14.toBitVec y)
    (hm : st.dmem ⊨ (r ↦₆₄ v) ∗ memRegion (r - BitVec.ofNat 64 (dd - 24)) (dd - 24) ∗ ((r + 8#64) ↦₆₄ c) ∗
      ((r + 16#64) ↦₆₄ c2) ∗ ((r + 24#64) ↦₆₄ ra.toBitVec) ∗
      (MidCells t.regs.r15.toBitVec t.regs.r14.toBitVec x y ∗ R)) :
    (goMC V dm false dd).Outcome dd x R ra t ⟨st, ra⟩ := by
  refine ret_out hdd y hrsp hdf hsaved hkept hrun hy ?_
  rw [hr]
  replace hm := Satisfies.mono (sepConj_mono_left (pointsTo64_memRegion r v)) hm
  refine Satisfies.mono ?_ hm
  refine entails_trans (Entails.of_eq (Q := (memRegion r 8 ∗ memRegion (r - BitVec.ofNat 64 (dd - 24)) (dd - 24) ∗
    ((r + 8#64) ↦₆₄ c) ∗ ((r + 16#64) ↦₆₄ c2)) ∗
    (((r + 24#64) ↦₆₄ ra.toBitVec) ∗ (MidCells t.regs.r15.toBitVec t.regs.r14.toBitVec x y ∗ R)))) ?_
  refine entails_trans (sepConj_mono_left (re3_fold h24 hdd c c2)) ?_
  exact Entails.of_eq

set_option maxHeartbeats 4000000 in
theorem r_re_p {k : Nat} (hk : XInfixAt code_inst_rev_go_p k) {V : Tables2} {dm dd : Nat}
    (ih : GoBelow V dm dd) (x : GoMArgs V) (R : SepProp) (ra : Int64) (t : MachineData)
    (hargs : (goMC V dm false dd).args x t.noMem) (hacc : (goMC V dm false dd).acc x t.noMem)
    (hstk : StackOK dd t) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hdd : dd < 2 ^ 64) (i : Nat) :
    (cuts V dm dd x R ra t).Region ((goMC V dm false dd).Outcome dd x R ra t) (.re_p i) := by
  xenter hk
  obtain ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept⟩, hge, hv, hjk, hj0, hw, hc⟩ := hpre
  dsimp only [goMC] at hargs hacc
  have hxok := XOK.of_args (dd := dd) hargs
  obtain ⟨hok, hvok, hAD, hkn, -, -, htop, hdi32, hdec, hbpL, hcut, hwl, hwb, -, hmi2, hsl, hlim, hrsp, -⟩ := hargs
  obtain ⟨hsa, hva, hwT, hrA⟩ := hacc
  have hdd' := hrsp hge
  have hjk' : i - t.regs.rbp.toBitVec.toNat < x.k := hjk
  have hj0' : i - t.regs.rbp.toBitVec.toNat ≠ 0 := hj0
  obtain ⟨hpl, hweq⟩ := Array.getElem?_eq_some_iff.1 hw
  obtain ⟨Ew, hdw⟩ : ∃ Ew, x.st.decodeE s.regs.rdi.toBitVec.toNat = some Ew := by
    have := hAD.2 _ hpl (by rw [← hAD.1]; exact hpl)
    rw [hweq] at this
    exact ⟨_, this⟩
  have hw32 := handle_lt32 hok.wf hdw
  have hbpN : s.regs.rbp.toBitVec.toNat = t.regs.rbp.toBitVec.toNat := by rw [hbp]
  have hbpL' : s.regs.rbp.toBitVec.toNat < satLbr := by rw [hbpN]; exact hbpL
  have hc' : lbrCut x.st s.regs.rdi.toBitVec.toNat s.regs.rbp.toBitVec.toNat = false := by rw [hbpN]; exact hc
  have hsa' := hsa
  rw [← h14, ← h15] at hsa'
  have hS := hsa'.state
  have hB := hsa'.arena
  have hrd : RdOK s.regs.rsp.toBitVec 32 := by
    have := StackOK.rd hstk hdd (j := 24) (n := 32) (by omega) (by omega)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 24 = s.regs.rsp.toBitVec by rw [hsp]; bv_omega] at this
  have hr8 : (s.regs.rsp.toBitVec - 8).toNat = t.regs.rsp.toBitVec.toNat - 32 := by rw [hsp]; bv_omega
  simp only [ReMem, MidCells, StoreCells2, WalkCellsM, WalkCells, StateCells, dep]
  xrun hk
  xcallRe ((ih (dd - 32) (by omega)).2) with
    (rex x (i - t.regs.rbp.toBitVec.toNat) t.regs.rbp.toBitVec.toNat Ew x.gen x.ws x.mi)
  case frame =>
    exact (s.regs.rsp.toBitVec ↦₆₄ s.regs.r13.toBitVec) ∗ ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ x.c48) ∗
      ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ BitVec.ofNat 64 x.k) ∗ ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ ra.toBitVec) ∗ R
  case room => exact dd - 24
  case hroom => omega
  case hD => omega
  case hmem =>
    simp only [goMC_pre, rex, StoreCells2, WalkCellsM, WalkCells, StateCells, callEntry, MachineData.noMem,
      Reg64s.get64, Reg64s.set64]
    xent
  case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; rw [hsp] at hal; bv_omega
  case hdf => exact hdf
  case hargs =>
    refine re_args (u := (callEntry s 0).noMem) (d := t.regs.rbp.toBitVec.toNat) false hxok hok hvok hAD (by omega) (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
      hmi2 hwl hsl hw32 hdw hbpL' hc' ?_ ?_ (fun h => absurd h (by decide))
    show x.lim.toNat ≤ (s.regs.rsp.toBitVec - 8).toNat →
      (s.regs.rsp.toBitVec - 8).toNat + 48 + dm ≤ dd - 32 + x.lim.toNat
    · rw [hr8]; omega
    · exact hbpN
  case hacc =>
    dsimp only [goMC, rex, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    exact ⟨hsa', by rw [h14]; exact hva, hwT, hrA⟩
  case hstk =>
    show StackAt (dd - 32) (s.regs.rsp.toBitVec - 8)
    rw [show s.regs.rsp.toBitVec - 8 = t.regs.rsp.toBitVec - BitVec.ofNat 64 32 by rw [hsp]; bv_omega]
    exact StackAt.down hstk hdd (by omega)
  case hend =>
    intro ra' a' s' hends hm'
    obtain ⟨rfl, h14', h15', hdf', hk'⟩ := hends
    exact Runs.done (Or.inl (exh_out (h14'.trans h14) (h15'.trans h15) hdf' (Kept.trans' hkept hk')
      (any_absorb (any_absorb (any_absorb (any_absorb hm'))))))
  case hret =>
    intro s' _
    rw [goMC_post]
    refine wpS_open6 (fun st' img' vi' gen' ws' c' hφ => ?_)
    simp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, afterCall] at hφ
    obtain ⟨hrun, hok', hvok', hva', hgr, hwl', hmi', hsl', -⟩ := hφ
    simp only [rex] at hrun hmi' hgr
    obtain ⟨-, hxt, had', -⟩ := run_spec (by rw [args_size]; exact Nat.le_refl _) (by omega) hbpL' hc' hok.wf hAD
      hdw hrun
    simp only [StoreCells2, WalkCellsM, WalkCells, StateCells, rex]
    xrun hk
    xend
    refine ret_re hdd (by omega) ⟨st', img', vi', gen', ws', x.c48⟩ (v := s.regs.r13.toBitVec) (c := x.c48) (c2 := BitVec.ofNat 64 x.k) hsp
      (by rw [hsp]; bv_omega) rfl ⟨hbx, hbp, h12, h13, h14, h15⟩
      (Kept.trans' hkept ⟨rfl, rfl, rfl, rfl⟩) ?_
      ⟨hok', hvok', by rw [← h14]; exact hva', hgr, hwl', hmi', hsl', hxt, had', rfl, hAD, fun h => absurd (h.at hw) (by rw [hc]; decide)⟩ ?_
    · rw [hbpN] at hrun
      exact go_bvar_reent hv (by omega) hkn (by rw [args_size]; exact Nat.le_refl _) hw (by omega) hc hrun
    · show m ⊨ _
      simp only [MidCells, StoreCells2, WalkCellsM, WalkCells, StateCells]
      rw [← h14, ← h15]
      xsep hm

set_option maxHeartbeats 4000000 in
theorem r_re_m {k : Nat} (hk : XInfixAt code_inst_rev_go_p k) {V : Tables2} {dm dd : Nat}
    (ih : GoBelow V dm dd) (x : GoMArgs V) (R : SepProp) (ra : Int64) (t : MachineData)
    (hargs : (goMC V dm false dd).args x t.noMem) (hacc : (goMC V dm false dd).acc x t.noMem)
    (hstk : StackOK dd t) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hdd : dd < 2 ^ 64) (i : Nat) (g : BitVec 32)
    (ws : List (BitVec 64)) :
    (cuts V dm dd x R ra t).Region ((goMC V dm false dd).Outcome dd x R ra t) (.re_m i g ws) := by
  xenter hk
  obtain ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept⟩, hge, ⟨hv, hjk, hj0, hw, hc⟩, hgl, hgm, hgs⟩ := hpre
  dsimp only [goMC] at hargs hacc
  have hxok := XOK.of_args (dd := dd) hargs
  obtain ⟨hok, hvok, hAD, hkn, -, -, htop, hdi32, hdec, hbpL, hcut, hwl, hwb, -, hmi2, hsl, hlim, hrsp, -⟩ := hargs
  obtain ⟨hsa, hva, hwT, hrA⟩ := hacc
  have hdd' := hrsp hge
  have hjk' : i - t.regs.rbp.toBitVec.toNat < x.k := hjk
  have hj0' : i - t.regs.rbp.toBitVec.toNat ≠ 0 := hj0
  obtain ⟨hpl, hweq⟩ := Array.getElem?_eq_some_iff.1 hw
  obtain ⟨Ew, hdw⟩ : ∃ Ew, x.st.decodeE s.regs.rdi.toBitVec.toNat = some Ew := by
    have := hAD.2 _ hpl (by rw [← hAD.1]; exact hpl)
    rw [hweq] at this
    exact ⟨_, this⟩
  have hw32 := handle_lt32 hok.wf hdw
  have hbpN : s.regs.rbp.toBitVec.toNat = t.regs.rbp.toBitVec.toNat := by rw [hbp]
  have hbpL' : s.regs.rbp.toBitVec.toNat < satLbr := by rw [hbpN]; exact hbpL
  have hc' : lbrCut x.st s.regs.rdi.toBitVec.toNat s.regs.rbp.toBitVec.toNat = false := by rw [hbpN]; exact hc
  have hsa' := hsa
  rw [← h14, ← h15] at hsa'
  have hS := hsa'.state
  have hB := hsa'.arena
  have hrd : RdOK s.regs.rsp.toBitVec 32 := by
    have := StackOK.rd hstk hdd (j := 24) (n := 32) (by omega) (by omega)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 24 = s.regs.rsp.toBitVec by rw [hsp]; bv_omega] at this
  have hr8 : (s.regs.rsp.toBitVec - 8).toNat = t.regs.rsp.toBitVec.toNat - 32 := by rw [hsp]; bv_omega
  simp only [ReMem, MidCells, StoreCells2, WalkCellsM, WalkCells, StateCells, dep]
  xrun hk
  obtain ⟨hdi', hi16⟩ := bvar_facts hok.wf hv hcut hbpL
  xcallRe ((ih (dd - 32) (by omega)).1) with
    (rex x (i - t.regs.rbp.toBitVec.toNat) t.regs.rbp.toBitVec.toNat Ew g ws true)
  case frame =>
    exact (s.regs.rsp.toBitVec ↦₆₄ s.regs.r13.toBitVec) ∗ ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ x.c48) ∗
      ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ BitVec.ofNat 64 x.k) ∗ ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ ra.toBitVec) ∗ R
  case room => exact dd - 24
  case hroom => omega
  case hD => omega
  case hmem =>
    simp only [goMC_pre, rex, StoreCells2, WalkCellsM, WalkCells, StateCells, callEntry, MachineData.noMem,
      Reg64s.get64, Reg64s.set64]
    xent
  case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; rw [hsp] at hal; bv_omega
  case hdf => exact hdf
  case hargs =>
    refine re_args (u := (callEntry { s with regs := { s.regs with r13 := ⟨BitVec.setWidth 64 g⟩ } } 0).noMem) (d := t.regs.rbp.toBitVec.toNat) (j := i - t.regs.rbp.toBitVec.toNat) (g := g) (ws := ws) true hxok hok hvok hAD (by omega)
      (fun _ => KOK.of_small (by omega) (by omega)) (fun _ => rfl)
      (fun _ => hgm) hgl hgs hw32 hdw hbpL' hc' ?_ ?_ ?_
    show x.lim.toNat ≤ (s.regs.rsp.toBitVec - 8).toNat →
      (s.regs.rsp.toBitVec - 8).toNat + 48 + dm ≤ dd - 32 + x.lim.toNat
    · rw [hr8]; omega
    · exact hbpN
    · intro _
      first
      | rfl
      | (simp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64])
      | (simp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, BitVec.setWidth_eq])
  case hacc =>
    dsimp only [goMC, rex, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    exact ⟨hsa', by rw [h14]; exact hva, hwT, hrA⟩
  case hstk =>
    show StackAt (dd - 32) (s.regs.rsp.toBitVec - 8)
    rw [show s.regs.rsp.toBitVec - 8 = t.regs.rsp.toBitVec - BitVec.ofNat 64 32 by rw [hsp]; bv_omega]
    exact StackAt.down hstk hdd (by omega)
  case hend =>
    intro ra' a' s' hends hm'
    obtain ⟨rfl, h14', h15', hdf', hk'⟩ := hends
    exact Runs.done (Or.inl (exh_out (h14'.trans h14) (h15'.trans h15) hdf' (Kept.trans' hkept hk')
      (any_absorb (any_absorb (any_absorb (any_absorb hm'))))))
  case hret =>
    intro s' _
    rw [goMC_post]
    refine wpS_open6 (fun st' img' vi' gen' ws' c' hφ => ?_)
    simp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, afterCall] at hφ
    obtain ⟨hrun, hok', hvok', hva', hgr, hwl', hmi', hsl', -⟩ := hφ
    simp only [rex] at hrun hmi' hgr
    obtain ⟨-, hxt, had', -⟩ := run_spec (by rw [args_size]; exact Nat.le_refl _) (by omega) hbpL' hc' hok.wf hAD
      hdw hrun
    simp only [StoreCells2, WalkCellsM, WalkCells, StateCells, rex]
    xrun hk
    xend
    refine ret_re hdd (by omega) ⟨st', img', vi', gen', ws', x.c48⟩ (v := s.regs.r13.toBitVec) (c := x.c48) (c2 := BitVec.ofNat 64 x.k) hsp
      (by rw [hsp]; bv_omega) rfl ⟨hbx, hbp, h12, h13, h14, h15⟩
      (Kept.trans' hkept ⟨rfl, rfl, rfl, rfl⟩) ?_
      ⟨hok', hvok', by rw [← h14]; exact hva', hgr, hwl', fun _ => hmi' trivial, hsl', hxt, had', rfl, hAD, fun h => absurd (h.at hw) (by rw [hc]; decide)⟩ ?_
    · rw [hbpN] at hrun
      exact go_bvar_reent hv (by omega) hkn (by rw [args_size]; exact Nat.le_refl _) hw (by omega) hc hrun
    · show m ⊨ _
      simp only [MidCells, StoreCells2, WalkCellsM, WalkCells, StateCells]
      rw [← h14, ← h15]
      xsep hm

set_option maxHeartbeats 4000000 in
theorem r_wrap {k : Nat} (hk : XInfixAt code_inst_rev_go_p k) {V : Tables2} {dm dd : Nat} (cal : CalleesM V dm)
    (x : GoMArgs V) (R : SepProp) (ra : Int64) (t : MachineData)
    (hargs : (goMC V dm false dd).args x t.noMem) (hacc : (goMC V dm false dd).acc x t.noMem)
    (hstk : StackOK dd t) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hdd : dd < 2 ^ 64) (i : Nat) :
    (cuts V dm dd x R ra t).Region ((goMC V dm false dd).Outcome dd x R ra t) (.wrap i) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept⟩, hge, hre⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  dsimp only [goMC] at hargs hacc
  obtain ⟨hok, hvok, hAD, hkn, -, -, htop, hdi32, hdec, hbpL, hcut, hwl, hwb, -, hmi2, hsl, hlim, hrsp, -⟩ := hargs
  obtain ⟨hsa, hva, hwT, hrA⟩ := hacc
  have hdd' := hrsp hge
  have hsa' := hsa
  rw [← h14, ← h15] at hsa'
  have hS := hsa'.state
  have hwr := memo_wrap hwl
  simp only [ReMem, MidCells, StoreCells2, WalkCellsM, WalkCells, StateCells, dep]
  xrun hk
  xcallRe cal.wrap with (⟨x.ws, x.wbase, x.gen + 1#32⟩ : Wrap.WrapArgs)
  case frame =>
    exact (s.regs.rsp.toBitVec ↦₆₄ s.regs.r13.toBitVec) ∗ ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ x.c48) ∗
      ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ BitVec.ofNat 64 x.k) ∗ ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ ra.toBitVec) ∗
      StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img ∗ V.cells s.regs.r14.toBitVec x.vi ∗
      ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗ ((s.regs.r14.toBitVec + 448#64) ↦₆₄ x.top) ∗
      ((s.regs.r14.toBitVec + 456#64) ↦₆₄ BitVec.ofNat 64 (i - t.regs.rbp.toBitVec.toNat)) ∗
      ConLecheX86.Prove.Store.pointsToWords32 (x.top - BitVec.ofNat 64 (4 * x.vs.length)) x.vs ∗
      ((s.regs.r14.toBitVec + 3840#64) ↦₆₄ kd48 (i - t.regs.rbp.toBitVec.toNat) t.regs.rbp.toBitVec.toNat) ∗ R
  case room => exact dd - 24
  case hroom => omega
  case hD => omega
  case hmem =>
    simp only [Wrap.wrapC, StoreCells2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    xent
  case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; rw [hsp] at hal; bv_omega
  case hdf => exact hdf
  case hargs => exact ⟨hwl, hwb⟩
  case hacc => exact ⟨hwT, hS.sub 532 4 (by omega), RdOK.of_wr (hS.sub 928 8 (by omega))⟩
  case hstk =>
    show StackAt 0 (s.regs.rsp.toBitVec - 8)
    rw [show s.regs.rsp.toBitVec - 8 = t.regs.rsp.toBitVec - BitVec.ofNat 64 32 by rw [hsp]; bv_omega]
    exact StackAt.mono (StackAt.down hstk hdd (by omega)) (Nat.zero_le _) (by omega)
  case hend => intro _ _ _ h; exact h.elim
  case hret =>
    intro s' hres
    simp only [Wrap.wrapC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, afterCall] at hres
    obtain ⟨-, hdi', -, -, -, -, -⟩ := hres
    simp only [Wrap.wrapC]
    xrun hk
    xcut (.re_m i 1#32 (clearStamps x.ws))
    · refine ⟨⟨hsp, hsaved, rfl, hkept⟩, hge, ?_, (length_clearStamps _).trans hwl,
        hwr.1 _ 0 (by decide), hwr.2.1⟩
      show ReFacts x t i s'.regs.rdi.toBitVec.toNat
      rw [hdi']; exact hre
    · simp only [ReMem, MidCells, StoreCells2, WalkCellsM, WalkCells, StateCells, dep]
      simp only [StoreCells2] at hm
      xsep hm

end ConLecheX86.F2.Prove.Walk.GoP
