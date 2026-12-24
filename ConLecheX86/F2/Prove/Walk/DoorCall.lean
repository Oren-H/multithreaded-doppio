import ConLecheX86.F2.Prove.Walk.WnOld
import ConLecheX86.F2.Prove.Walk.GoMBase
import ConLecheX86.F2.Prove.Walk.GoC
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Walk.Door
open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK NumCells NumCellsW numW OldMem OldMemW oldC oldW OArgs one_ne_numW)
open ConLecheX86.F2.Prove.Walk.GoM (any_absorb wpS_open6 wpS_open2')
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk ConLecheX86.Prove.Walk.GoM
open_if_ns ConLecheX86.F2.Prove.Walk

/-- The state behind the two calls: the caller's saved registers but `r13`, the callee's rest. All fields stand written out, so that a projection of it is one of them. -/
@[reducible] def afterDoor (s s' : MachineData) (r13 : UInt64) : MachineData :=
  { regs := { rax := s'.regs.rax, rbx := s.regs.rbx, rcx := s'.regs.rcx, rdx := s'.regs.rdx, rsi := s'.regs.rsi, rdi := s'.regs.rdi, rsp := s.regs.rsp,
              rbp := s.regs.rbp, r8 := s'.regs.r8, r9 := s'.regs.r9, r10 := s'.regs.r10, r11 := s'.regs.r11, r12 := s.regs.r12, r13 := r13,
              r14 := s.regs.r14, r15 := s.regs.r15 }
    zmms := s'.zmms, status := s'.status, df := false, dmem := s'.dmem }

/-- **The two calls as one step**: `g` the older walk's ghost values with the table as it stands, `nst` the counter's state. -/
theorem door_call [XHost] {V : Tables2} {dm dd' : Nat}
    (hold : Pin.MeetsPin oldW 16 (Kraken.Labels.label! "inst_rev_n_old")) (hgo : (goMC V dm true dd').Meets dd' (Kraken.Labels.label! "inst_rev_go_m"))
    {aw : Width} {tgt1 tgt2 : RelRegOrMem} {rest : Program} {Q : MachineData → Prop} {Ex : Int64 → MachineData → Prop}
    {s : MachineData} {P : SepProp} {g : GoMArgs V} {nst : NumSt} {D : Nat} {F : SepProp}
    (htgt1 : ∀ m, Satisfies P m → ∀ pr, @TargetIs _ (.mk aw) tgt1 { s with dmem := m } pr (Kraken.Labels.label! "inst_rev_n_old").toBitVec)
    (htgt2 : ∀ (s2 : MachineData) (m : DataMem), True → ∀ pr, @TargetIs _ (.mk aw) tgt2 { s2 with dmem := m } pr (Kraken.Labels.label! "inst_rev_go_m").toBitVec)
    (h24 : 24 ≤ D) (hroom : 8 + dd' ≤ D) (hD : D < 2 ^ 64)
    (hmem : P ⊢ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 D) D ∗
      ((StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec g.img ∗ V.cells s.regs.r14.toBitVec g.vi ∗ WalkCellsM s.regs.r14.toBitVec g.toGoArgs g.gen g.ws g.c48) ∗
        NumCellsW s.regs.r14.toBitVec nst 1#32 ∗ F))
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hwl : g.ws.length = aWords) (hwb : g.wbase.toNat + 8 * aWords ≤ 2 ^ 64) (hsl : ConLecheX86.Prove.Walk.StampsLe g.gen g.ws) (hN : nst.num < 2 ^ 16)
    (hcx : s.regs.rcx.toBitVec.toNat = g.k) (hbp : s.regs.rbp.toBitVec.toNat < 2 ^ 16)
    (hA : ∀ (r : MachineData) (gen : BitVec 32) (ws : List (BitVec 64)), r.regs.rdi = s.regs.rdi → r.regs.rbp = s.regs.rbp →
      r.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8 → r.regs.r13.toBitVec = BitVec.setWidth 64 gen → ws.length = aWords →
      ConLecheX86.Prove.Walk.StampsLe gen ws → MemoInv Rest.none g.args g.vs.length g.st gen ws →
      (goMC V dm true dd').args { g with gen := gen, ws := ws, c48 := kd48 g.k s.regs.rbp.toBitVec.toNat, mi := true, q := Rest.none } r)
    (hsa : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec g.img) (hva : V.acc s.regs.r14.toBitVec g.vi) (hwW : WrOK g.wbase (8 * aWords))
    (hrA : RdOK (g.top - BitVec.ofNat 64 (4 * g.vs.length)) (4 * g.vs.length))
    (hstk : StackAt (D - 8) (s.regs.rsp.toBitVec - 8))
    (hend : ∀ (a' : Int64) (s' : MachineData), a' = Kraken.Labels.label! "cl_exhausted" →
      s'.regs.r14 = s.regs.r14 → s'.regs.r15 = s.regs.r15 → s'.df = false → (s'.dmem ⊨ anyHeap ∗ F) → Ex a' s')
    (hret : ∀ (s' : MachineData) (r13 : UInt64) (st' : Store) (img' : StoreImg2) (vi' : V.Img) (gen' : BitVec 32) (ws' : List (BitVec 64)) (c' : BitVec 64),
      instRevGoF2 memoNever g.args g.vs.length g.k s.regs.rdi.toBitVec.toNat s.regs.rbp.toBitVec.toNat
          { st := g.st } = some (s'.regs.rax.toBitVec.toNat, { st := st' }) →
      StoreImgOK2 st' img' → V.ok st' img' vi' → V.acc s.regs.r14.toBitVec vi' → Grow2 g.img img' → ws'.length = aWords → ConLecheX86.Prove.Walk.StampsLe gen' ws' →
      wpS rest Q Ex (afterDoor s s' r13)
        (Satisfies (memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 D) D ∗
          ((StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec img' ∗ V.cells s.regs.r14.toBitVec vi' ∗ WalkCellsM s.regs.r14.toBitVec g.toGoArgs gen' ws' c') ∗
            NumCells s.regs.r14.toBitVec { nst with old := nst.num } ∗ F)))) :
    wpS (.instr (.regular aw .W64 (.call tgt1)) :: .instr (.regular aw .W64 (.call tgt2)) :: rest) Q Ex s (Satisfies P) := by
  refine Pin.wpS_callPin (x := ((⟨g.args, g.vs.length, g.st, g.gen, g.wbase, g.ws, g.c48, nst⟩, 1#32) : OArgs × BitVec 32)) (D := D)
    (F := StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec g.img ∗ V.cells s.regs.r14.toBitVec g.vi ∗
      (((s.regs.r14.toBitVec + 56#64) ↦₆₄ g.lim) ∗ ((s.regs.r14.toBitVec + 448#64) ↦₆₄ g.top) ∗ ((s.regs.r14.toBitVec + 456#64) ↦₆₄ BitVec.ofNat 64 g.k)) ∗
      ConLecheX86.Prove.Store.pointsToWords32 (g.top - BitVec.ofNat 64 (4 * g.vs.length)) g.vs ∗ F)
    htgt1 hold (by omega) hD ?_ hal hdf ⟨hwl, hwb, hsl, fun h => absurd h (one_ne_numW hN), hbp⟩ ?_ ?_ ?_ ?_
  · refine Entails.trans hmem (sepConj_mono_right (Entails.of_eq ?_))
    show _ = OldMemW s.regs.r14.toBitVec _ 1#32 ∗ _
    simp only [WalkCellsM, WalkCells, StateCells, OldMemW]
    ac_rfl
  · intro s1
    refine wpS_open2' (fun gen' wo' hφ => ?_)
    obtain ⟨h13, hdi, -, hl, hsl', hmo⟩ := hφ
    refine wpS_callR' (c := goMC V dm true dd')
      (x := { g with gen := gen', ws := wo', c48 := kd48 g.k s.regs.rbp.toBitVec.toNat, mi := true, q := Rest.none }) (D := D)
      (F := NumCells s.regs.r14.toBitVec { nst with old := nst.num } ∗ F) (fun m _ pr => htgt2 _ m trivial pr) hgo hroom hD ?_ hal rfl
      (hA _ gen' wo' hdi rfl rfl h13 hl hsl' hmo) ?_ ?_ ⟨hsa, hva, hwW, hrA⟩ (hstk.mono (by omega) (by omega))
    · refine sepConj_mono_right (Entails.of_eq ?_)
      show OldMem s.regs.r14.toBitVec _ gen' wo' (kd48 s.regs.rcx.toBitVec.toNat s.regs.rbp.toBitVec.toNat) { nst with old := nst.num } ∗ _ =
        (StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec g.img ∗ V.cells s.regs.r14.toBitVec g.vi ∗
          WalkCellsM s.regs.r14.toBitVec _ gen' wo' (kd48 g.k s.regs.rbp.toBitVec.toNat)) ∗ _
      rw [hcx]
      simp only [OldMem, StateCells, WalkCellsM, WalkCells]
      ac_rfl
    · intro s2 _
      refine wpS_open6 (fun st' img' vi' gen2 ws2 c2 hφ => ?_)
      obtain ⟨hrun, hok', hvok', hva', hgr, hwl', -, hsl2, -, -, -⟩ := hφ
      have hrun' : instRevGoF2 memoNever g.args g.vs.length g.k s.regs.rdi.toBitVec.toNat s.regs.rbp.toBitVec.toNat { st := g.st } =
          some (s2.regs.rax.toBitVec.toNat, { st := st' }) := by
        have h : instRevGoF2 memoNever g.args g.vs.length g.k s1.regs.rdi.toBitVec.toNat s.regs.rbp.toBitVec.toNat { st := g.st } =
          some (s2.regs.rax.toBitVec.toNat, { st := st' }) := hrun
        rwa [show s1.regs.rdi = s.regs.rdi from hdi] at h
      exact hret s2 s1.regs.r13 st' img' vi' gen2 ws2 c2 hrun' hok' hvok' hva' hgr hwl' hsl2
    · intro ra a' s' he hm'
      obtain ⟨h1, h2, h3, h4, -⟩ := he
      exact hend a' s' h1 h2 h3 h4 (any_absorb hm')
  · intro ra a' s' he _
    exact he.elim
  · exact ⟨hsa.state, hwW⟩
  · exact hstk.mono (by omega) (by omega)

end ConLecheX86.F2.Prove.Walk.Door
