import ConLecheX86.F2.Prove.Walk.WnGBase
import ConLecheX86.F2.Prove.Walk.WnOld
import ConLecheX86.F2.Prove.Walk.GoEBase
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Walk.GoN
open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK NInv OldOK NumCells numW keyN OldMem oldC OArgs)
open ConLecheX86.F2.Prove.Walk.GoM (any_absorb grow_trans wpS_open6 wpS_open2')
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk ConLecheX86.Prove.Walk.GoM
open_if_ns ConLecheX86.F2.Prove.Walk

/-- The memo's cells but the number and a depth's step: one piece while the text steps. -/
@[irreducible] def OldRest (S wbase : BitVec 64) (m : MemN) : SepProp :=
  (((S + 532#64) ↦₃₂ m.gen) ∗ ((S + 928#64) ↦₆₄ wbase) ∗ (wbase ↦₆₄* m.ws) ∗ ((S + 3840#64) ↦₆₄ m.c48)) ∗
    ((S + 3644#64) ↦₃₂ numW m.nst.old) ∗ ((S + ConLecheX86.F2.Prove.Walk.Wn.oWn) ↦₆₄* m.nst.wn) ∗
      ConLecheX86.Hand.Kept.WkTab.WkCells S m.nst.wk

theorem oldPart_open (S wbase : BitVec 64) (m : MemN) :
    OldPart S wbase m = ((S + 3640#64) ↦₃₂ numW m.nst.num) ∗ ((S + 3648#64) ↦₆₄ ConLecheX86.Hand.Kept.wnStep) ∗ OldRest S wbase m := by
  unfold OldRest
  simp only [OldPart, NumCells]
  ac_rfl

/-- The ghost values of the older walk on the term `E` at the stage `c`, the count `j`. -/
def oldG {V : Tables2} (x : GoMArgs V) (c : St V) (j : Nat) (E : Expr) (gen : BitVec 32) (ws : List (BitVec 64)) (c48 : BitVec 64) :
    ConLecheX86.F2.Prove.Walk.GoMArgs V :=
  { st := c.st, img := c.img, vi := c.vi, As := x.As, vs := x.vs, top := x.top, k := j, E := E, ws := ws, wbase := x.wbase, gen := gen, lim := x.lim, mi := true,
    c48 := c48, q := Rest.none }

/-- The state behind the two calls: the caller's saved registers but `r13`, the callee's rest. All fields stand written out, so that a projection of it is one of them. -/
@[reducible] def afterWay (s s' : MachineData) (r13 : UInt64) : MachineData :=
  { regs := { rax := s'.regs.rax, rbx := s.regs.rbx, rcx := s'.regs.rcx, rdx := s'.regs.rdx, rsi := s'.regs.rsi, rdi := s'.regs.rdi, rsp := s.regs.rsp,
              rbp := s.regs.rbp, r8 := s'.regs.r8, r9 := s'.regs.r9, r10 := s'.regs.r10, r11 := s'.regs.r11, r12 := s.regs.r12, r13 := r13,
              r14 := s.regs.r14, r15 := s.regs.r15 }
    zmms := s'.zmms, status := s'.status, df := false, dmem := s'.dmem }

/-- **The two calls as one step.** -/
theorem way_call [XHost] {V : Tables2} {dm dd dd' : Nat} {goC : Contract (ConLecheX86.F2.Prove.Walk.GoMArgs V)} {e : Int64}
    (hold : Pin.MeetsPin oldC 16 (Kraken.Labels.label! "inst_rev_n_old")) (hgo : goC.Meets dd' e)
    (hgp : goC.pre = (ConLecheX86.F2.Prove.Walk.goMC V dm true dd').pre) (hgq : goC.post = (ConLecheX86.F2.Prove.Walk.goMC V dm true dd').post)
    (hge : goC.ends = (ConLecheX86.F2.Prove.Walk.goMC V dm true dd').ends) (hga : goC.acc = (ConLecheX86.F2.Prove.Walk.goMC V dm true dd').acc)
    {aw : Width} {tgt1 tgt2 : RelRegOrMem} {rest : Program} {Q : MachineData → Prop} {Ex : Int64 → MachineData → Prop}
    {s t : MachineData} {P : SepProp} {x : GoMArgs V} {c : St V} {j D : Nat} {E : Expr} {F : SepProp}
    (htgt1 : ∀ m, Satisfies P m → ∀ pr, @TargetIs _ (.mk aw) tgt1 { s with dmem := m } pr (Kraken.Labels.label! "inst_rev_n_old").toBitVec)
    (htgt2 : ∀ (s2 : MachineData) (m : DataMem), True → ∀ pr, @TargetIs _ (.mk aw) tgt2 { s2 with dmem := m } pr e.toBitVec)
    (h24 : 24 ≤ D) (hroom : 8 + dd' ≤ D) (hD : D < 2 ^ 64)
    (hmem : P ⊢ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 D) D ∗
      (cellsAt { x with k := j } s.regs.r15.toBitVec s.regs.r14.toBitVec c ∗ F))
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hx : (goMC V dm true dd).args x t) (ha : (goMC V dm true dd).acc x t) (h14 : s.regs.r14 = t.regs.r14) (h15 : s.regs.r15 = t.regs.r15)
    (hc : StOK x t.regs.r14.toBitVec c) (hcx : s.regs.rcx.toBitVec.toNat = j) (hbp : s.regs.rbp.toBitVec.toNat < 2 ^ 16)
    (hjn : j ≤ x.vs.length) (hdec : c.st.decodeE s.regs.rdi.toBitVec.toNat = some E)
    (hA : ∀ (r : MachineData) (gen : BitVec 32) (ws : List (BitVec 64)), r.regs.rdi = s.regs.rdi → r.regs.rbp = s.regs.rbp →
      r.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8 → r.regs.r13.toBitVec = BitVec.setWidth 64 gen → ws.length = aWords →
      ConLecheX86.Prove.Walk.StampsLe gen ws → ConLecheX86.F2.Prove.Walk.MemoInv Rest.none x.args x.vs.length c.st gen ws →
      goC.args (oldG x c j E gen ws (kd48 j s.regs.rbp.toBitVec.toNat)) r)
    (hstk : StackAt (D - 8) (s.regs.rsp.toBitVec - 8))
    (hend : ∀ (a' : Int64) (s' : MachineData), a' = Kraken.Labels.label! "cl_exhausted" →
      s'.regs.r14 = s.regs.r14 → s'.regs.r15 = s.regs.r15 → s'.df = false → (s'.dmem ⊨ anyHeap ∗ F) → Ex a' s')
    (hret : ∀ (s' : MachineData) (r13 : UInt64) (st' : Store) (img' : StoreImg2) (vi' : V.Img) (ws' : MemN),
      instRevGoF2 memoNever x.args x.vs.length j s.regs.rdi.toBitVec.toNat s.regs.rbp.toBitVec.toNat
          { st := c.st } = some (s'.regs.rax.toBitVec.toNat, { st := st' }) →
      StOK x t.regs.r14.toBitVec ⟨st', img', vi', x.gen, ws'⟩ → (∃ E', st'.decodeE s'.regs.rax.toBitVec.toNat = some E') → Ext c.st st' →
      wpS rest Q Ex (afterWay s s' r13)
        (Satisfies (memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 D) D ∗
          (cellsAt { x with k := j } s.regs.r15.toBitVec s.regs.r14.toBitVec ⟨st', img', vi', x.gen, ws'⟩ ∗ F)))) :
    wpS (.instr (.regular aw .W64 (.call tgt1)) :: .instr (.regular aw .W64 (.call tgt2)) :: rest) Q Ex s (Satisfies P) := by
  obtain ⟨hm1, hm2, hm3, hm4, hm5, hm6⟩ := id hc.memo
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hwb, -, -, -, -, -, -, -⟩ := id hx
  obtain ⟨hsa, -, hwW, hrA, -⟩ := id ha
  refine Pin.wpS_callPin (x := (⟨x.args, x.vs.length, c.st, c.ws.gen, x.wbase, c.ws.ws, c.ws.c48, c.ws.nst⟩ : OArgs)) (D := D)
    (F := StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec c.img ∗ V.cells s.regs.r14.toBitVec c.vi ∗ StateCells s.regs.r14.toBitVec x.lim x.top j ∗
      ConLecheX86.Prove.Store.pointsToWords32 (x.top - BitVec.ofNat 64 (4 * x.vs.length)) x.vs ∗ MarkLaw x.mark x.lim c.ws ∗ F)
    htgt1 hold (by lia) hD ?_ hal hdf ⟨hc.wlen, hwb, hc.stamps, hm1, by rw [hm2]; exact hm3, hm5, hbp⟩ ?_ ?_ ?_ ?_
  · refine Entails.trans hmem (sepConj_mono_right (Entails.of_eq ?_))
    show _ = OldMem s.regs.r14.toBitVec _ c.ws.gen c.ws.ws c.ws.c48 c.ws.nst ∗ _
    simp only [cellsAt, WalkCellsM, WalkCells, OldPart, OldMem]
    ac_rfl
  · intro s1
    refine wpS_open2' (fun gen' wo' hφ => ?_)
    obtain ⟨h13, hdi, -, hl, hsl, hmo⟩ := hφ
    refine wpS_callR' (c := goC) (x := oldG x c j E gen' wo' (kd48 j s.regs.rbp.toBitVec.toNat)) (D := D)
      (F := NumCells s.regs.r14.toBitVec { c.ws.nst with old := c.ws.nst.num } ∗ MarkLaw x.mark x.lim c.ws ∗ F) (fun m _ pr => htgt2 _ m trivial pr) hgo hroom hD ?_ hal rfl
      (hA _ gen' wo' hdi rfl rfl h13 hl hsl hmo) ?_ ?_ ?_ ?_
    · rw [hgp]
      refine sepConj_mono_right (Entails.of_eq ?_)
      show OldMem s.regs.r14.toBitVec _ gen' wo' (kd48 s.regs.rcx.toBitVec.toNat s.regs.rbp.toBitVec.toNat) { c.ws.nst with old := c.ws.nst.num } ∗ _ =
        (StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec c.img ∗ V.cells s.regs.r14.toBitVec c.vi ∗
          ConLecheX86.F2.Prove.Walk.WalkCellsM s.regs.r14.toBitVec _ gen' wo' (kd48 j s.regs.rbp.toBitVec.toNat)) ∗ _
      rw [hcx]
      simp only [OldMem, StateCells, ConLecheX86.F2.Prove.Walk.WalkCellsM, ConLecheX86.F2.Prove.Walk.WalkCells,
        ConLecheX86.F2.Prove.Walk.StateCells, oldG]
      ac_rfl
    · intro s2 _
      rw [hgq]
      refine wpS_open6 (fun st' img' vi' gen2 ws2 c2 hφ => ?_)
      obtain ⟨hrun, hok', hvok', hva', hgr, hwl', hm', hsl', -, hg', -⟩ := hφ
      obtain rfl : gen2 = gen' := hg' rfl
      have hrun' : instRevGoF2 memoNever x.args x.vs.length j s.regs.rdi.toBitVec.toNat s.regs.rbp.toBitVec.toNat { st := c.st } =
          some (s2.regs.rax.toBitVec.toNat, { st := st' }) := by
        have h : instRevGoF2 memoNever x.args x.vs.length j s1.regs.rdi.toBitVec.toNat s.regs.rbp.toBitVec.toNat { st := c.st } =
          some (s2.regs.rax.toBitVec.toNat, { st := st' }) := hrun
        rwa [show s1.regs.rdi = s.regs.rdi from hdi] at h
      obtain ⟨-, hxt, ha', hr⟩ := run_specE (args_size x ▸ Nat.le_refl _) hjn hc.ok.wf hc.args hdec hrun'
      have hc' : StOK x t.regs.r14.toBitVec
          ⟨st', img', vi', x.gen, ⟨gen2, ws2, c2, { c.ws.nst with old := c.ws.nst.num }⟩⟩ :=
        ⟨hok', hvok', by rw [← h14]; exact hva', grow_trans hc.grow hgr, hwl',
          ⟨⟨hm1.num, Nat.le_refl _, hm1.len, hm1.fresh, hm1.wk⟩, hm2, hm3, hm4.ext (args_size x ▸ Nat.le_refl _) hc.ok.wf2 hc.args hok'.wf2 hxt, fun _ => hm' rfl,
            ConLecheX86.F2.Prove.Walk.Wn.WkInv.ext (args_size x ▸ Nat.le_refl _) hm6 hc.ok.wf2 hc.args hok'.wf2 hxt⟩,
          hsl', Ext.trans hc.ext hxt, ha'⟩
      refine wpS_conseq (fun m hm => Satisfies.mono (sepConj_mono_right (Entails.of_eq ?_)) hm) (hret s2 s1.regs.r13 st' img' vi' _ hrun' hc' ⟨_, hr⟩ hxt)
      show (StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec img' ∗ V.cells s.regs.r14.toBitVec vi' ∗
        ConLecheX86.F2.Prove.Walk.WalkCellsM s.regs.r14.toBitVec _ gen2 ws2 c2) ∗ _ = _
      simp only [cellsAt, WalkCellsM, WalkCells, OldPart, StateCells, ConLecheX86.F2.Prove.Walk.WalkCellsM, ConLecheX86.F2.Prove.Walk.WalkCells,
        ConLecheX86.F2.Prove.Walk.StateCells, oldG]
      rw [show MarkLaw x.mark x.lim ⟨gen2, ws2, c2, { c.ws.nst with old := c.ws.nst.num }⟩ = MarkLaw x.mark x.lim c.ws from rfl]
      ac_rfl
    · intro ra a' s' he hm'
      rw [hge] at he
      obtain ⟨h1, h2, h3, h4, -⟩ := he
      exact hend a' s' h1 h2 h3 h4 (any_absorb (any_absorb hm'))
    · rw [hga]
      refine ⟨?_, ?_, hwW, hrA⟩
      · show StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec c.img
        rw [h14, h15]; exact hsa.of_grow hc.grow
      · show V.acc s.regs.r14.toBitVec c.vi
        rw [h14]; exact hc.vacc
    · exact hstk.mono (by lia) (by lia)
  · intro ra a' s' he _
    exact he.elim
  · exact ⟨by show WrOK s.regs.r14.toBitVec 4096; rw [h14]; exact hsa.state, hwW⟩
  · exact hstk.mono (by lia) (by lia)

/-- **What the two ways call.** -/
structure Older [XHost] (V : Tables2) (dm : Nat) : Prop where
  old : Pin.MeetsPin oldC 16 (Kraken.Labels.label! "inst_rev_n_old")
  goM : ∀ dd, (ConLecheX86.F2.Prove.Walk.goMC V dm true dd).Meets dd (Kraken.Labels.label! "inst_rev_go_m")
  goE : ∀ dd, (goEC V dm dd).Meets dd (Kraken.Labels.label! "inst_rev_go_e")
  /-- The room of `inst_rev_n_old` below a binder's frame. -/
  dm16 : 16 ≤ dm

/-- What `inst_rev_go_e` asks on the term `E` at the stage `c`. -/
theorem oldG_argsE [XHost] {V : Tables2} {dm dd dd' : Nat} {x : GoMArgs V} {s t r : MachineData} {S : BitVec 64} {c : St V} {E : Expr}
    {gen : BitVec 32} {ws : List (BitVec 64)} (hx : (goMC V dm true dd).args x t) (hc : StOK x S c)
    (hdi : s.regs.rdi.toBitVec.toNat < 2 ^ 32) (hdec : c.st.decodeE s.regs.rdi.toBitVec.toNat = some E) (hsi : s.regs.rbp.toBitVec.toNat = satLbr)
    (hcut : lbrCut c.st s.regs.rdi.toBitVec.toNat satLbr = false)
    (hrsp : x.lim.toNat ≤ (s.regs.rsp.toBitVec - 8).toNat → (s.regs.rsp.toBitVec - 8).toNat + 48 + dm ≤ dd' + x.lim.toNat)
    (e1 : r.regs.rdi = s.regs.rdi) (e2 : r.regs.rbp = s.regs.rbp) (e3 : r.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8)
    (h13 : r.regs.r13.toBitVec = BitVec.setWidth 64 gen) (hl : ws.length = aWords) (hsl : ConLecheX86.Prove.Walk.StampsLe gen ws)
    (hm : ConLecheX86.F2.Prove.Walk.MemoInv Rest.none x.args x.vs.length c.st gen ws) :
    (goEC V dm dd').args (oldG x c x.k E gen ws (kd48 x.k s.regs.rbp.toBitVec.toNat)) r := by
  obtain ⟨-, -, -, hkn, hk, -, htop, -, -, -, -, -, hwb, -, -, -, hlim, -, -, -⟩ := hx
  obtain ⟨hk0, -, hkk⟩ := hk rfl
  have hK : ConLecheX86.F2.Prove.Walk.KOK x.vs.length x.k := ⟨hk0, hkk⟩
  rw [← e1] at hdi hdec hcut
  rw [← e3] at hrsp
  exact ⟨hc.ok, hc.vok, hc.args, hkn, hK, by rw [hsi]; rfl, htop, hdi, hdec, by rw [e2]; exact hsi, hcut, hl, hwb, rfl, hm, hsl, hlim, hrsp, h13, RestOK.none _ _ _ _⟩

/-- A binder's type is a child at the binder's own depth. -/
theorem kidS_bin (lam : Bool) (ty b : Nat) : KidS (ConLecheX86.F2.Prove.Walk.GoM.binNode lam ty b) ty := by cases lam <;> exact Or.inl rfl

/-- `r13` at a call on a child of the same depth. -/
theorem key13 [XHost] {V : Tables2} {dm dd : Nat} {x : GoMArgs V} {t : MachineData} (hx : (goMC V dm true dd).args x t) {a b : UInt64} (h13 : a = t.regs.r13)
    (hb : b = t.regs.rbp) : a.toBitVec = keyN 0 b.toBitVec.toNat x.gen.toNat := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hx
  rw [h13, hb]; exact h rfl

theorem gen_range [XHost] {V : Tables2} {dm dd : Nat} {x : GoMArgs V} {t : MachineData} (hx : (goMC V dm true dd).args x t) : 1 ≤ x.gen.toNat ∧ x.gen.toNat < 2 ^ 16 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, h1, h2, -⟩ := hx
  obtain ⟨k1, k2, k3, -⟩ := h2 (h1 rfl)
  exact ⟨k3, k2 ▸ k1.num⟩

/-- `r13` at a call on a body: one step more. -/
theorem key13B [XHost] {V : Tables2} {dm dd : Nat} {x : GoMArgs V} {t : MachineData} (hx : (goMC V dm true dd).args x t) {a : BitVec 64} (h13 : a = t.regs.r13.toBitVec)
    {b : Nat} (hb : b = t.regs.rbp.toBitVec.toNat + 1) (hlt : b < satLbr) : ConLecheX86.Hand.Kept.wnStep + a = keyN 0 b x.gen.toNat := by
  rw [BitVec.add_comm, h13, key13 hx rfl rfl, hb, ConLecheX86.F2.Prove.Walk.Wn.keyN_deeper (hb ▸ hlt) (gen_range hx).1 (gen_range hx).2]

theorem r13_edge {V : Tables2} {x : GoMArgs V} {S : BitVec 64} {c : St V} [XHost] (hc : StOK x S c) {d : Nat} (hd : d < satLbr) {rbp : BitVec 64} (hb : rbp.toNat = d + 1)
    (he : 65535 ≤ rbp.toNat) :
    (BitVec.setWidth 64 (numW c.ws.nst.num) - rbp) <<< 32 - 2654364105#64 - ConLecheX86.Hand.Kept.wnStep = keyN 0 d x.gen.toNat := by
  rw [← hc.memo.2.1]
  have h := ConLecheX86.F2.Prove.Walk.Wn.keyN_edge hd (hc.memo.2.1 ▸ hc.memo.2.2.1) hc.memo.1.num hb he
  unfold numW
  exact h

end ConLecheX86.F2.Prove.Walk.GoN
