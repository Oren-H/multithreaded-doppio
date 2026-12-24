import ConLecheX86.F2.Prove.Head.RProjOpenCuts
import ConLecheX86.F2.Prove.F7.ReduceProj
import ConLecheX86.F2.Prove.F7.Infer.ProjBase

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Link.Head
open ConLecheX86.Prove.F7 (KSig KnotWords cStackSlack fuelTop LiveE resH)
open ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.Head.POpen

variable [XHost] {L : Lim2} {W : KView} {hs : W.Stk} {K : EnvV → Nat → Bool → KnotH} {C : EnvV → Bool → KnotH → WmFns}
  {wm : WMem (KView.withEnv W)}
variable {n : Nat} {y : KArgs (KView.withEnv W) RunA} {R : SepProp} {ra : Int64} {t : MachineData} {b : BitVec 64}
  {M : Except Stop ((Handle × Bool) × RState)}

/-- **The registers inside**: the arena's base and its access, the state area's, the area's; the head. -/
theorem OCom.regs {S : Handle} {i : Nat} {g g' : G W} {run : RM Next} {q₀ q : MachineData} (h : Facts L hs K C wm n y t b M .disp g q₀)
    (ho : OCom L K C wm n y t b S i g run g' q) :
    q.regs.r14.toBitVec = y.S ∧ q.regs.r15.toBitVec = y.B ∧ RdOK q.regs.r15.toBitVec (4 * g'.x.img.us.length) ∧ WrOK q.regs.r14.toBitVec 4096 ∧
      WrOK q.regs.rbp.toBitVec 24880 ∧ q.regs.rbp.toBitVec.toNat + 24880 < 2 ^ 64 ∧ KAcc (KView.withEnv W) y.S y.B g'.x := by
  have h14 : q.regs.r14.toBitVec = y.S := by rw [ho.fway.r14]; exact h.run.h14
  have h15 : q.regs.r15.toBitVec = y.B := by rw [ho.fway.r15]; exact h.run.h15
  have hacc := KAcc.of_geom h.acc ho.fway.geom
  refine ⟨h14, h15, h15 ▸ hacc.1.2.1, h14 ▸ hacc.1.1, ?_, ?_, hacc⟩
  · rw [ho.fway.rbp]; exact h.run.acc.1
  · rw [ho.fway.rbp]; exact h.run.acc.2

omit [XHost] in
/-- The projection's words: its structure's name, its structure, the field. -/
theorem proj_words {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h S x : Nat} {i : Nat} (hv : st.viewE? h = some (.proj S i x)) :
    img.us.getD (h + 2) 0#32 = BitVec.ofNat 32 S ∧ img.us.getD (h + 3) 0#32 = BitVec.ofNat 32 x ∧ LiveE st x ∧ x < h ∧ S < 2 ^ 32 ∧ x < 2 ^ 32 ∧
      h + 8 ≤ img.us.length ∧ i < 2 ^ 64 ∧ u64At img.us (h + 6) = BitVec.ofNat 64 i ∧ ∃ v, st.node? S = some (.n v) := by
  obtain ⟨h1, h2, h3, h4⟩ := ConLecheX86.Prove.F7.Infer.Body.Proj.proj_kids hok.wf hv
  obtain ⟨-, -, -, hh, hh32⟩ := ConLecheX86.F2.Prove.F7.Infer.Body.App.live_facts hok (by rw [LiveE, hv]; rfl : LiveE st h)
  have hF : u64At img.us (h + 2) = pack S x ∧ u64At img.us (h + 6) = BitVec.ofNat 64 i :=
    ConLecheX86.F2.Prove.F7.Infer.Body.Proj.fields_of_view hok.arena hv
  have hS : S < 2 ^ 32 := by lia
  have hx : x < 2 ^ 32 := by lia
  obtain ⟨g1, g2⟩ := u64At_pack hF.1 hS hx
  refine ⟨g1, g2, h4, h2, hS, hx, ?_, ConLecheX86.Prove.F7.Infer.Body.Proj.proj_fits hok.wf hv, hF.2, h3⟩
  have hs := (live_facts2 hok hv).2.2.2.1
  simpa [Node.units, Node.small, Node.words] using hs

omit [XHost] in
/-- A variable's number. -/
theorem bvar_words {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} {j : Nat} (hv : st.viewE? h = some (.bvar j)) :
    u64At img.us (h + 2) = BitVec.ofNat 64 j ∧ h + 4 ≤ img.us.length := by
  have hF : u64At img.us (h + 2) = BitVec.ofNat 64 j := (ConLecheX86.F2.Prove.F7.Infer.Body.Proj.fields_of_view hok.arena hv).1
  have hs := (live_facts2 hok hv).2.2.2.1
  have hu : (Node.e (.bvar j)).units = 6 := rfl
  rw [hu] at hs
  exact ⟨hF, by lia⟩

omit [XHost] in
/-- A word of the area as the register that has loaded it. -/
theorem zx {v : Nat} (h : v < 2 ^ 32) : BitVec.setWidth 64 (BitVec.ofNat 32 v) = BitVec.ofNat 64 v := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; lia

set_option maxHeartbeats 3200000 in
theorem r_po {k0 : Nat} (hk : XInfixAt WmCode.code_wm_run k0) {post : MachineState → Prop} (S : Handle) (i : Nat) (x : Handle) {g : G W} {q₀ : MachineData}
    (h : Facts L hs K C wm n y t b M .disp g q₀) (g' : G W) :
    (ocuts L K C wm n y R ra t b S i x g).Region post (.po g') := by
  xenter hk
  obtain ⟨ho, hv⟩ := hpre
  obtain ⟨h14, h15, hB, hS, hA, hA2, hacc⟩ := ho.regs h
  obtain ⟨hw2, hw3, hlx, hxh, hS32, hx32, hlen, -⟩ := proj_words ho.fway.rep.1 hv
  obtain ⟨-, -, -, hh, hh32⟩ := ConLecheX86.F2.Prove.F7.Infer.Body.App.live_facts ho.fway.rep.1 (by rw [LiveE, hv]; rfl : LiveE g'.σ.store g'.s.t)
  have hbn : s.regs.rbx.toBitVec.toNat = g'.s.t := by rw [ho.rbx, BitVec.toNat_ofNat]; lia
  obtain rfl := ho.fway.rbp
  simp only [Mem, ConLecheX86.F2.Prove.F7.Infer.Body.App.KCells_eq, HwC] at hmem ⊢
  rw [← h15] at hmem ⊢
  xrun hk
  xcut (.pv g' x g'.s.e g'.s.A.nx)
  · have hnx := ho.wf.hi
    refine ⟨⟨ho.fway.next (s' := g'.s) (w' := g'.w) rfl ⟨rfl, rfl, ho.fway.df, rfl, rfl⟩, ho.rbx, ho.r13, ho.r12, ho.view, ho.hw, ho.wf, ho.c, ho.env, ho.note⟩, ?_,
      ho.r12, Nat.le_refl _, ho.env.proj ho.fway.rep.1.wf hv, hv⟩
    rw [hbn, hw3]; exact zx hx32
  · simp only [Mem, ConLecheX86.F2.Prove.F7.Infer.Body.App.KCells_eq, HwC]
    rw [← h15]; exact hm
  · have hnx := ho.wf.hi
    simp only [Area.recHi] at hnx
    lia

omit [XHost] in
theorem u32z {v : Nat} (h : v < 2 ^ 32) (hz : BitVec.ofNat 32 v = 0#32) : v = 0 := by
  have := congrArg BitVec.toNat hz
  simp only [BitVec.toNat_ofNat] at this; lia

omit [XHost] in
theorem u32nz {v : Nat} (hz : (BitVec.ofNat 32 v == 0#32) = false) : v ≠ 0 := by
  rintro rfl; exact absurd hz (by decide)

omit [XHost] in
/-- The slot's address as the text computes it from a variable's number. -/
theorem var_addr (b : BitVec 64) {e j : Nat} (h : j < e) :
    slotAt b e + -BitVec.ofNat 64 j * 4#64 - 4#64 = slotAt b (e - 1 - j) := by
  obtain ⟨k, rfl⟩ : ∃ k, e = j + 1 + k := ⟨e - (j + 1), by lia⟩
  rw [show j + 1 + k - 1 - j = k by lia]
  simp only [slotAt, Area.off]
  rw [show 128 + 4 * (j + 1 + k) = (128 + 4 * k) + (4 * j + 4) by lia]
  rw [← BitVec.ofNat_add_ofNat (128 + 4 * k) (4 * j + 4), ← BitVec.ofNat_add_ofNat (4 * j) 4]
  have h4 : BitVec.ofNat 64 (4 * j) = BitVec.ofNat 64 j * 4#64 := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; lia
  rw [h4, BitVec.neg_mul]
  generalize BitVec.ofNat 64 j * 4#64 = r
  generalize BitVec.ofNat 64 (128 + 4 * k) = w
  rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl]
  ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

theorem way_call {l : Lab} {g g' : G W} {run run' : RM Next} {q q' : MachineData} (h : FWay L K C n y t b l g run g' q)
    {σ' : RState} {x' : KImg (KView.withEnv W)} {φ' : Nat} (hx : run g'.σ = run' σ') (hrep : KRep (KView.withEnv W) y.fe x' σ')
    (hgeo : KGeom (KView.withEnv W) g'.x x') (hext : g'.σ.store.Ext σ'.store) (hφ : φ' ≤ g'.φ) (hpads : KPadsKept g'.σ.store σ'.store g'.x.img x'.img)
    (s' : MS) (w' : HW) (hr : q'.regs.rbp = q.regs.rbp ∧ q'.regs.rsp = q.regs.rsp ∧ q'.df = false ∧ q'.regs.r14 = q.regs.r14 ∧ q'.regs.r15 = q.regs.r15) :
    FWay L K C n y t b l g run' ⟨s', σ', x', φ', w'⟩ q' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hr
  exact
    { step := h.step.trans hx
      nr := h.nr
      rbp := by rw [h1]; exact h.rbp
      rsp := by rw [h2]; exact h.rsp
      df := h3
      r14 := by rw [h4]; exact h.r14
      r15 := by rw [h5]; exact h.r15
      rep := hrep
      geom := KGeom.trans h.geom hgeo
      ext := h.ext.trans hext
      fuel := Nat.le_trans hφ h.fuel
      pads := KPadsKept.trans h.ext hext h.pads hpads }

/-- The common state at another place inside: the ghost and the memory as they were. -/
theorem OCom.at' {S : Handle} {i : Nat} {g g' : G W} {run run' : RM Next} {q q' : MachineData} (ho : OCom L K C wm n y t b S i g run g' q)
    (hrun : run g'.σ = run' g'.σ) (hr : q'.regs.rbp = q.regs.rbp ∧ q'.regs.rsp = q.regs.rsp ∧ q'.df = q.df ∧ q'.regs.r14 = q.regs.r14 ∧
      q'.regs.r15 = q.regs.r15) (hr' : q'.regs.rbx = q.regs.rbx ∧ q'.regs.r13 = q.regs.r13 ∧ q'.regs.r12 = q.regs.r12) :
    OCom L K C wm n y t b S i g run' g' q' where
  fway := ho.fway.next (s' := g'.s) (w' := g'.w) hrun ⟨hr.1, hr.2.1, hr.2.2.1.trans ho.fway.df, hr.2.2.2.1, hr.2.2.2.2⟩
  rbx := by rw [hr'.1]; exact ho.rbx
  r13 := by rw [hr'.2.1]; exact ho.r13
  r12 := by rw [hr'.2.2]; exact ho.r12
  view := ho.view
  hw := ho.hw
  wf := ho.wf
  c := ho.c
  env := ho.env
  note := ho.note

omit [XHost] in
/-- The walk ends. -/
theorem from_end {P : WmP} {s : MS} {S x z y' : Handle} {i e : Nat} {σ : RState} (h : followVar P s.A x s.e z e σ = .ok ((s.A, y', e, false), σ)) :
    openFrom P s S i x z e σ = openRest P s S i y' e σ := by
  rw [openFrom, runBind h]; rfl

omit [XHost] in
/-- The walk ends at a node of a slot or a record. -/
theorem from_node {P : WmP} {s : MS} {S x z y' : Handle} {i e : Nat} {σ : RState} (h : followVar P s.A x s.e z e σ = .ok ((s.A, y', s.e, true), σ)) :
    openFrom P s S i x z e σ = openAsk P s S i y' s.e σ := by
  rw [openFrom, runBind h]; rfl

end ConLecheX86.F2.Prove.Head.POpen
