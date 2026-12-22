import ConLecheX86.Hand.Prove.F7.InlineKnot
import ConLecheX86.F2.Prove.F5.MkAppNK
import ConLecheX86.Hand.Prove.F5.InlineLoops
import ConLecheX86.Hand.Prove.F5.InlineLoopsN
import ConLecheX86.Hand.Prove.F7.InlineKnotMk

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F5.Spine
open ConLecheX86.F2.Prove.F7 (KView KArgs KImg KAt KCells KRep KGeom KAcc KPadsKept StoreStep2)
open ConLecheX86.Prove.F7 (LiveE)
open ConLecheX86.Prove.Exit
open ConLecheX86.Hand.Prove.F5.InlineLoops
open ConLecheX86.Hand.Prove.F5.InlineLoopsN
open ConLecheX86.Hand.Prove.F7.InlineKnot (any_drop mkOut mkOut_eq)

namespace ConLecheX86.Hand.Prove.F7.InlineKnotN

variable [XHost] (V : KView)

/-- **The mk loop with the base in `r13` at a caller in the knot form.** -/
theorem mk_exit_knotN13 (hV : TablesKeep2 V.T) {β : Type} {L : String} {rest : Program} {k e : Nat}
    (hb : XInfixAt (mkBlkN13 L ++ rest) k) (he : k + (mkBlkN13 L).length + rest.length = e)
    (dg : Nat) (hdg : dg + 8 < 2 ^ 64)
    (hmk : ConLecheX86.F2.Prove.Store.MkApp.mkAppC2.Meets dg (Kraken.Labels.label! "st_mk_app"))
    {T : MachineState → Prop} {s : MachineData} {M : DataMem → Prop}
    (y : KArgs V β) (x : KImg V) (σ : RState) (φ : Nat) (F : SepProp)
    (f0 i0 n : Nat) (A : BitVec 64) (ws : List (BitVec 32))
    (hmem : ∀ m, M m → m ⊨ KAt V y x φ (ConLecheX86.Prove.Store.pointsToWords32 A ws) s.regs.rsp.toBitVec F)
    (h14 : s.regs.r14.toBitVec = y.S) (h15 : s.regs.r15.toBitVec = y.B)
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hbx : s.regs.rbx.toBitVec = 0#64 - BitVec.ofNat 64 n)
    (hB : s.regs.r13.toBitVec.toNat = A.toNat + 4 * (i0 + n)) (hn : 0 < n)
    (hwl : i0 + n ≤ ws.length) (hwb : 4 * ws.length + A.toNat ≤ 2 ^ 64)
    (hax : s.regs.rax.toBitVec.toNat = f0) (hf : LiveE σ.store f0)
    (hcs : ∀ c ∈ ws, LiveE σ.store c.toNat)
    (hrep : KRep V y.fe x σ) (hacc : KAcc V y.S y.B x)
    (hra : RdOK A (4 * ws.length))
    (hneed : y.lo.toNat + dg + 8 ≤ s.regs.rsp.toBitVec.toNat)
    (harea : StackArea y.lo (s.regs.rsp.toBitVec - 8#64))
    (hret : ∀ (s' : MachineData) (v : Handle) (st' : Store) (img' : StoreImg2), KeptMk s s' →
      s'.regs.rbx.toBitVec = 0#64 →
      mkAppNWF2 σ.store f0 (((ws.drop i0).take n).map (·.toNat)) = some (v, st') →
      s'.regs.rax.toBitVec.toNat = v → LiveE st' v →
      KRep V y.fe (ConLecheX86.F2.Prove.F5.MkAppNK.imgOf V x img') { σ with store := st' } →
      KGeom V x (ConLecheX86.F2.Prove.F5.MkAppNK.imgOf V x img') → σ.store.Ext st' →
      KPadsKept σ.store st' x.img img' →
      wpS rest (fun s'' => Runs (Host.addrOf e) s'' T) (fun a s'' => Runs a s'' T) (mkOut s s')
        (SepProp.Satisfies (KAt V y (ConLecheX86.F2.Prove.F5.MkAppNK.imgOf V x img') φ
          (ConLecheX86.Prove.Store.pointsToWords32 A ws) s.regs.rsp.toBitVec F)))
    (hgu : ∀ st : MachineState, GiveUpAt s st.pc st.data → SepProp.Satisfies (anyHeap ∗ F) st.data.dmem →
      Runs st.pc st.data T) :
    ExitS (fun a s' => Runs a s' T) (Kraken.Labels.label! L) s M := by
  have hrl := s.regs.rsp.toBitVec.isLt
  have hsub : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hsplit : memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat) =
      memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
        (memRegion (s.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 dg) dg ∗
          memRegion y.lo ((s.regs.rsp.toBitVec - 8#64).toNat - dg - y.lo.toNat)) := by
    rw [memRegion_split_below (n := 8) (by omega), ← hsub,
      memRegion_split_below (r := s.regs.rsp.toBitVec - 8#64) (n := dg) (by omega)]
  have hcl : ((ws.drop i0).take n).length = n := by
    simp only [List.length_take, List.length_drop]; omega
  let ax : ConLecheX86.F2.Prove.F5.MkAppN.Args V.T := ⟨σ.store, x.img, x.tv, (ws.drop i0).take n⟩
  let Fm : SepProp := V.envCells y.S y.B x.env ∗ (ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) x.hs) ∗ V.keptCells y.S y.B x.kept ∗
    ConLecheX86.Prove.F7.KnotWords y.S y.lim φ y.e ∗
    memRegion y.lo ((s.regs.rsp.toBitVec - 8#64).toNat - dg - y.lo.toNat) ∗ F
  obtain ⟨hsr, hsw⟩ := StackArea.guard (slack := dg) harea (by omega)
  refine mk_exit_atN13 (infix_append_left hb) V.T hV dg hdg hmk ax f0 i0 A ws Fm hal hdf
    (by rw [hcl]; exact hbx) (by rw [hcl]; exact hB) (by rw [hcl]; exact hn) (by rw [hcl])
    (by rw [hcl]; exact hwl) hwb hax
    (ConLecheX86.F2.Prove.F5.MkAppNK.decode_of_live hrep.1.wf hf)
    (fun c hc => ConLecheX86.F2.Prove.F5.MkAppNK.decode_of_live hrep.1.wf
      (hcs c (List.mem_of_mem_drop (List.mem_of_mem_take hc))))
    hrep.1 hrep.2.1 (by rw [h14, h15]; exact hacc.1) (by rw [h14]; exact hacc.2.1) hra hsr hsw ?_ ?_ ?_
  ·
    intro m hm
    refine Satisfies.mono ?_ (hmem m hm)
    simp only [ax, Fm, KAt, KCells, ConLecheX86.Prove.F7.p32_eq]
    rw [hsplit, h14, h15]
    xent
  ·
    intro s' st' img' hK hbx' hW hok' hvok' hstep hext hlv hsa' hm'
    have hkrep : KRep V y.fe (ConLecheX86.F2.Prove.F5.MkAppNK.imgOf V x img') { σ with store := st' } :=
      ⟨hok', hvok', V.env_step hrep.2.2.1 hrep.1 hext hstep, V.h_step hrep.2.2.2.1 hext,
        V.kept_step hrep.2.2.2.2 hrep.1 hext hstep⟩
    have hgeom : KGeom V x (ConLecheX86.F2.Prove.F5.MkAppNK.imgOf V x img') :=
      ⟨⟨hstep.1.len, hstep.1.top, hstep.1.tabs⟩, V.tGeom_refl _, rfl, rfl, V.keptGeom_refl _⟩
    have hpads : KPadsKept σ.store st' x.img img' :=
      ConLecheX86.F2.Prove.F7.KPadsKept.of_old hrep.1.top hstep.1.old
    have hk' : KAt V y (ConLecheX86.F2.Prove.F5.MkAppNK.imgOf V x img') φ (ConLecheX86.Prove.Store.pointsToWords32 A ws)
        s.regs.rsp.toBitVec F = (memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
          memRegion (s.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 dg) dg ∗
          ((StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec img' ∗ V.T.cells s.regs.r14.toBitVec ax.vi ∗
            X86WP.Heap.pointsToWords32 A ws) ∗ Fm)) := by
      simp only [ax, Fm, KAt, KCells, ConLecheX86.F2.Prove.F5.MkAppNK.imgOf, ConLecheX86.Prove.F7.p32_eq]
      rw [hsplit, h14, h15]
      simp only [sepConj_assoc]
      ac_nf
    have hm2 : s'.dmem ⊨ KAt V y (ConLecheX86.F2.Prove.F5.MkAppNK.imgOf V x img') φ (ConLecheX86.Prove.Store.pointsToWords32 A ws)
        s.regs.rsp.toBitVec F := by
      rw [hk']; exact hm'
    have hr := runs_of_wpS_cont (post := T) (infix_append_right hb) hm2
      (by rw [he]; exact hret s' s'.regs.rax.toBitVec.toNat st' img' hK hbx' hW rfl hlv hkrep hgeom hext hpads)
    rw [show ({ mkOut s s' with dmem := s'.dmem } : MachineData) = mkOut s s' from rfl, mkOut_eq hK] at hr
    exact hr
  ·
    intro st hg hm'
    exact hgu st hg (any_drop hm' (by simp only [Fm]; xent))

/-- **The mk loop with the base in `rbp` at a caller in the knot form.** -/
theorem mk_exit_knotNbp (hV : TablesKeep2 V.T) {β : Type} {L : String} {rest : Program} {k e : Nat}
    (hb : XInfixAt (mkBlkNbp L ++ rest) k) (he : k + (mkBlkNbp L).length + rest.length = e)
    (dg : Nat) (hdg : dg + 8 < 2 ^ 64)
    (hmk : ConLecheX86.F2.Prove.Store.MkApp.mkAppC2.Meets dg (Kraken.Labels.label! "st_mk_app"))
    {T : MachineState → Prop} {s : MachineData} {M : DataMem → Prop}
    (y : KArgs V β) (x : KImg V) (σ : RState) (φ : Nat) (F : SepProp)
    (f0 i0 n : Nat) (A : BitVec 64) (ws : List (BitVec 32))
    (hmem : ∀ m, M m → m ⊨ KAt V y x φ (ConLecheX86.Prove.Store.pointsToWords32 A ws) s.regs.rsp.toBitVec F)
    (h14 : s.regs.r14.toBitVec = y.S) (h15 : s.regs.r15.toBitVec = y.B)
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hbx : s.regs.rbx.toBitVec = 0#64 - BitVec.ofNat 64 n)
    (hB : s.regs.rbp.toBitVec.toNat = A.toNat + 4 * (i0 + n)) (hn : 0 < n)
    (hwl : i0 + n ≤ ws.length) (hwb : 4 * ws.length + A.toNat ≤ 2 ^ 64)
    (hax : s.regs.rax.toBitVec.toNat = f0) (hf : LiveE σ.store f0)
    (hcs : ∀ c ∈ ws, LiveE σ.store c.toNat)
    (hrep : KRep V y.fe x σ) (hacc : KAcc V y.S y.B x)
    (hra : RdOK A (4 * ws.length))
    (hneed : y.lo.toNat + dg + 8 ≤ s.regs.rsp.toBitVec.toNat)
    (harea : StackArea y.lo (s.regs.rsp.toBitVec - 8#64))
    (hret : ∀ (s' : MachineData) (v : Handle) (st' : Store) (img' : StoreImg2), KeptMk s s' →
      s'.regs.rbx.toBitVec = 0#64 →
      mkAppNWF2 σ.store f0 (((ws.drop i0).take n).map (·.toNat)) = some (v, st') →
      s'.regs.rax.toBitVec.toNat = v → LiveE st' v →
      KRep V y.fe (ConLecheX86.F2.Prove.F5.MkAppNK.imgOf V x img') { σ with store := st' } →
      KGeom V x (ConLecheX86.F2.Prove.F5.MkAppNK.imgOf V x img') → σ.store.Ext st' →
      KPadsKept σ.store st' x.img img' →
      wpS rest (fun s'' => Runs (Host.addrOf e) s'' T) (fun a s'' => Runs a s'' T) (mkOut s s')
        (SepProp.Satisfies (KAt V y (ConLecheX86.F2.Prove.F5.MkAppNK.imgOf V x img') φ
          (ConLecheX86.Prove.Store.pointsToWords32 A ws) s.regs.rsp.toBitVec F)))
    (hgu : ∀ st : MachineState, GiveUpAt s st.pc st.data → SepProp.Satisfies (anyHeap ∗ F) st.data.dmem →
      Runs st.pc st.data T) :
    ExitS (fun a s' => Runs a s' T) (Kraken.Labels.label! L) s M := by
  have hrl := s.regs.rsp.toBitVec.isLt
  have hsub : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hsplit : memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat) =
      memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
        (memRegion (s.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 dg) dg ∗
          memRegion y.lo ((s.regs.rsp.toBitVec - 8#64).toNat - dg - y.lo.toNat)) := by
    rw [memRegion_split_below (n := 8) (by omega), ← hsub,
      memRegion_split_below (r := s.regs.rsp.toBitVec - 8#64) (n := dg) (by omega)]
  have hcl : ((ws.drop i0).take n).length = n := by
    simp only [List.length_take, List.length_drop]; omega
  let ax : ConLecheX86.F2.Prove.F5.MkAppN.Args V.T := ⟨σ.store, x.img, x.tv, (ws.drop i0).take n⟩
  let Fm : SepProp := V.envCells y.S y.B x.env ∗ (ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) x.hs) ∗ V.keptCells y.S y.B x.kept ∗
    ConLecheX86.Prove.F7.KnotWords y.S y.lim φ y.e ∗
    memRegion y.lo ((s.regs.rsp.toBitVec - 8#64).toNat - dg - y.lo.toNat) ∗ F
  obtain ⟨hsr, hsw⟩ := StackArea.guard (slack := dg) harea (by omega)
  refine mk_exit_atNbp (infix_append_left hb) V.T hV dg hdg hmk ax f0 i0 A ws Fm hal hdf
    (by rw [hcl]; exact hbx) (by rw [hcl]; exact hB) (by rw [hcl]; exact hn) (by rw [hcl])
    (by rw [hcl]; exact hwl) hwb hax
    (ConLecheX86.F2.Prove.F5.MkAppNK.decode_of_live hrep.1.wf hf)
    (fun c hc => ConLecheX86.F2.Prove.F5.MkAppNK.decode_of_live hrep.1.wf
      (hcs c (List.mem_of_mem_drop (List.mem_of_mem_take hc))))
    hrep.1 hrep.2.1 (by rw [h14, h15]; exact hacc.1) (by rw [h14]; exact hacc.2.1) hra hsr hsw ?_ ?_ ?_
  ·
    intro m hm
    refine Satisfies.mono ?_ (hmem m hm)
    simp only [ax, Fm, KAt, KCells, ConLecheX86.Prove.F7.p32_eq]
    rw [hsplit, h14, h15]
    xent
  ·
    intro s' st' img' hK hbx' hW hok' hvok' hstep hext hlv hsa' hm'
    have hkrep : KRep V y.fe (ConLecheX86.F2.Prove.F5.MkAppNK.imgOf V x img') { σ with store := st' } :=
      ⟨hok', hvok', V.env_step hrep.2.2.1 hrep.1 hext hstep, V.h_step hrep.2.2.2.1 hext,
        V.kept_step hrep.2.2.2.2 hrep.1 hext hstep⟩
    have hgeom : KGeom V x (ConLecheX86.F2.Prove.F5.MkAppNK.imgOf V x img') :=
      ⟨⟨hstep.1.len, hstep.1.top, hstep.1.tabs⟩, V.tGeom_refl _, rfl, rfl, V.keptGeom_refl _⟩
    have hpads : KPadsKept σ.store st' x.img img' :=
      ConLecheX86.F2.Prove.F7.KPadsKept.of_old hrep.1.top hstep.1.old
    have hk' : KAt V y (ConLecheX86.F2.Prove.F5.MkAppNK.imgOf V x img') φ (ConLecheX86.Prove.Store.pointsToWords32 A ws)
        s.regs.rsp.toBitVec F = (memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
          memRegion (s.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 dg) dg ∗
          ((StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec img' ∗ V.T.cells s.regs.r14.toBitVec ax.vi ∗
            X86WP.Heap.pointsToWords32 A ws) ∗ Fm)) := by
      simp only [ax, Fm, KAt, KCells, ConLecheX86.F2.Prove.F5.MkAppNK.imgOf, ConLecheX86.Prove.F7.p32_eq]
      rw [hsplit, h14, h15]
      simp only [sepConj_assoc]
      ac_nf
    have hm2 : s'.dmem ⊨ KAt V y (ConLecheX86.F2.Prove.F5.MkAppNK.imgOf V x img') φ (ConLecheX86.Prove.Store.pointsToWords32 A ws)
        s.regs.rsp.toBitVec F := by
      rw [hk']; exact hm'
    have hr := runs_of_wpS_cont (post := T) (infix_append_right hb) hm2
      (by rw [he]; exact hret s' s'.regs.rax.toBitVec.toNat st' img' hK hbx' hW rfl hlv hkrep hgeom hext hpads)
    rw [show ({ mkOut s s' with dmem := s'.dmem } : MachineData) = mkOut s s' from rfl, mkOut_eq hK] at hr
    exact hr
  ·
    intro st hg hm'
    exact hgu st hg (any_drop hm' (by simp only [Fm]; xent))

end ConLecheX86.Hand.Prove.F7.InlineKnotN
