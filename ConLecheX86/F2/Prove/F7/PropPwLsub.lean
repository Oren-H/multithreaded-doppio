import ConLecheX86.F2.Prove.F7.PropPwLsubSpec
import ConLecheX86.F2.Prove.F7.G7aCode
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F5.Spine2
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F7.PropPwLsub
import X86WP.Loop.Tactic

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env

namespace ConLecheX86.F2.Prove.F7.PropPw
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.PropPw

open_if_ns ConLecheX86.F2.Prove.F7

section Facts

theorem const_facts {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h c us : Handle}
    {vs : List Handle} (hv : st.viewE? h = some (.const c us)) (hc : ∃ v, st.node? c = some (.n v))
    (hl : st.viewLs? us = some vs) :
    img.us.getD (h + 2) 0 = BitVec.ofNat 32 c ∧ img.us.getD (h + 3) 0 = BitVec.ofNat 32 us ∧ c < 2 ^ 32 ∧
      us < 2 ^ 32 ∧ h + 8 ≤ img.us.length := by
  obtain ⟨-, hf, -, hspan, -⟩ := live_facts2 hok hv
  have hc32 : c < 2 ^ 32 := by
    obtain ⟨v, hv'⟩ := hc
    exact (handle_bounds hok.wf hv').2
  have hus32 : us < 2 ^ 32 := by
    have hn' : st.node? us = some (.ls vs) := by
      unfold Store.viewLs? at hl
      split at hl
      · rename_i u hu; cases hl; exact hu
      · exact absurd hl (by simp)
    exact (handle_bounds hok.wf hn').2
  have hf' : u64At img.us (h + 2) = pack c us := hf
  obtain ⟨h2, h3⟩ := u64At_pack hf' hc32 hus32
  refine ⟨h2, h3, hc32, hus32, ?_⟩
  have hu : (Node.e (.const c us)).units = 8 := rfl
  rw [hu] at hspan
  exact hspan

theorem llist_facts {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {us : Nat} {vs : List Nat}
    (hl : st.viewLs? us = some vs) :
    (∀ i (hi : i < vs.length), (img.us.getD (us + 4 + i) 0).toNat = vs[i]) ∧ us + 4 + vs.length ≤ img.top := by
  have hn' : st.node? us = some (.ls vs) := by
    unfold Store.viewLs? at hl
    split at hl
    · rename_i u hu; cases hl; exact hu
    · exact absurd hl (by simp)
  obtain ⟨ent, he, hn⟩ := node?_eq_some hn'
  have hf := (hok.arena.node us ent he).2
  rw [hn] at hf
  refine ⟨hf.2, ?_⟩
  have h1 := (hok.wf2.span us ent he).2
  rw [hn] at h1
  have hu : (Node.ls vs).units = 2 * (2 + (vs.length + 1) / 2) := rfl
  rw [hu] at h1
  rw [hok.top]
  simp only [Handle] at h1 ⊢
  lia

/-- The levels of a level list node, as u32 cells of the arena from unit `us + 4` (`B + 16 + 4 us`). -/
theorem arena_holds {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) (e : EnvImg) {us : Nat}
    {vs : List Nat} (hl : st.viewLs? us = some vs) :
    ConLecheX86.F2.Prove.F7.KLoc.Holds img e vs.length vs (ConLecheX86.Prove.F7.KLoc.arena (us + 4)) := by
  obtain ⟨hc, htop⟩ := llist_facts hok hl
  refine ⟨htop, ?_⟩
  intro i hi
  rw [hc i hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

/-- A counted u32 list at word `p` of an environment area: its handles at u32 index `2 p + 1`. -/
theorem env_holds (img : StoreImg2) {e : EnvImg} {A : BitVec 64} {lim p : Nat} {L : List Nat}
    (hA : A = e.eb ∨ A = e.rb) (hL : ListAt (ConLecheX86.F2.Prove.F7.areaWs e A) lim p L)
    (hlim : lim ≤ (ConLecheX86.F2.Prove.F7.areaWs e A).length) :
    ConLecheX86.F2.Prove.F7.KLoc.Holds img e L.length L (ConLecheX86.Prove.F7.KLoc.env A (2 * p + 1)) := by
  obtain ⟨hw, -, hv⟩ := hL
  unfold listWords at hw
  refine ⟨hA, by lia, ?_⟩
  intro i hi
  have h1 : (2 * p + 1 + i) / 2 = p + (i + 1) / 2 := by lia
  have h2 : (2 * p + 1 + i) % 2 = (i + 1) % 2 := by lia
  have := hv i hi
  simp only [u32At, ConLecheX86.Prove.Store.fld] at this
  simp only [ConLecheX86.Prove.F7.u32W, h1, h2]
  rw [show L.getD i 0 = L[i] by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]]
  exact this

theorem envCells_split_at {S A : BitVec 64} {e : EnvImg} (hA : A = e.eb ∨ (A = e.rb ∧ e.rb ≠ e.eb)) :
    ∃ G, EnvCells S e = (A ↦₆₄* ConLecheX86.F2.Prove.F7.areaWs e A) ∗ G := by
  rcases hA with rfl | ⟨rfl, hne⟩
  · have hw : ConLecheX86.F2.Prove.F7.areaWs e e.eb = e.ews := by simp [ConLecheX86.F2.Prove.F7.areaWs]
    rw [hw]
    exact ⟨_, by
      unfold EnvCells
      simp only [sepConj_left_comm _ (e.eb ↦₆₄* e.ews)]
      rfl⟩
  · have hw : ConLecheX86.F2.Prove.F7.areaWs e e.rb = e.rws := by simp [ConLecheX86.F2.Prove.F7.areaWs, hne]
    rw [hw]
    exact ⟨_, by
      unfold EnvCells
      simp only [sepConj_comm (e.mb ↦₆₄* e.mws) (e.rb ↦₆₄* e.rws), sepConj_left_comm _ (e.rb ↦₆₄* e.rws)]
      rfl⟩

theorem crec_facts {st : Store} {fe : EnvV} {img : StoreImg2} {e : EnvImg} {c : CInfoH} {rax rdx : BitVec 64}
    (hR : ConLecheX86.F2.Prove.Env.EnvRep st fe img e) (hca : ConLecheX86.Prove.Env.CRecAt e c rax rdx)
    (hne : e.rws ≠ [] → e.rb ≠ e.eb) :
    (rdx = e.eb ∨ (rdx = e.rb ∧ e.rb ≠ e.eb)) ∧ ∃ o lim, rax = rdx + BitVec.ofNat 64 (8 * o) ∧
      lim ≤ (ConLecheX86.F2.Prove.F7.areaWs e rdx).length ∧
      CRecOK (ConLecheX86.F2.Prove.F7.areaWs e rdx) lim o c ∧
      rdx.toNat + 8 * (ConLecheX86.F2.Prove.F7.areaWs e rdx).length ≤ 2 ^ 64 := by
  obtain ⟨o, ⟨hrax, hrdx, hok⟩ | ⟨hrax, hrdx, hok⟩⟩ := hca
  · subst hrdx
    have hw : ConLecheX86.F2.Prove.F7.areaWs e e.eb = e.ews := by simp [ConLecheX86.F2.Prove.F7.areaWs]
    rw [hw]
    exact ⟨Or.inl rfl, o, e.et, hrax, hR.et_le, hok, hR.eb_geom.2⟩
  · subst hrdx
    have hl : e.rws ≠ [] := by
      intro h0
      have h1 := hok.1
      have h2 := hR.rt_le
      rw [h0] at h2
      simp at h2
      lia
    have hne' := hne hl
    have hw : ConLecheX86.F2.Prove.F7.areaWs e e.rb = e.rws := by
      simp [ConLecheX86.F2.Prove.F7.areaWs, hne']
    rw [hw]
    exact ⟨Or.inr ⟨rfl, hne'⟩, o, e.rt, hrax, hR.rt_le, hok, (Nat.le_of_lt hR.rb_geom.2)⟩

/-- ENV holds words (`et ≥ 1`). -/
theorem ews_ne {st : Store} {fe : EnvV} {img : StoreImg2} {e : EnvImg}
    (hR : ConLecheX86.F2.Prove.Env.EnvRep st fe img e) : e.ews ≠ [] := by
  intro h0
  have h1 := hR.et_pos
  have h2 := hR.et_le
  rw [h0] at h2
  simp at h2
  lia

/-- The area at `A` is writable (so readable). -/
theorem area_wr [XHost] {e : EnvImg} {A : BitVec 64} (hacc : EnvAcc e)
    (hA : A = e.eb ∨ (A = e.rb ∧ e.rb ≠ e.eb)) :
    WrOK A (8 * (ConLecheX86.F2.Prove.F7.areaWs e A).length) := by
  rcases hA with rfl | ⟨rfl, hne⟩
  · rw [show ConLecheX86.F2.Prove.F7.areaWs e e.eb = e.ews by simp [ConLecheX86.F2.Prove.F7.areaWs]]
    exact hacc.1
  · rw [show ConLecheX86.F2.Prove.F7.areaWs e e.rb = e.rws by simp [ConLecheX86.F2.Prove.F7.areaWs, hne]]
    exact hacc.2.2.2

/-- `B + Y * 4 + c` as one offset above `B`. -/
theorem addr_eq4 {B Y : BitVec 64} {p c d : Nat} (hY : Y.toNat = p) (hd : d = 4 * p + c) (_h : 4 * p + c < 2 ^ 64) :
    B + Y * 4#64 + BitVec.ofNat 64 c = B + BitVec.ofNat 64 d := by
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_mul, hY, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, hd]
  lia

end Facts

section Region

variable [XHost] (W : KView)

noncomputable abbrev lsubM : ConLecheX86.Prove.F7.PropPw.LsubA → EnvV → Bool → RM Handle :=
  fun x _ _ => Red.substLHF2 x.ci.cv.lps x.vs x.u

/-- The outcome of `lsubC` (the post of the region). -/
abbrev lsubOut (ndS : Nat) (x : KArgs (KView.withEnv W) ConLecheX86.Prove.F7.PropPw.LsubA) (R : SepProp)
    (ra : Int64) (t : MachineData) : MachineState → Prop :=
  (rmC (KView.withEnv W) (ConLecheX86.Prove.F7.PropPw.lsubSig ndS) lsubM fuelTop).Outcome 0 x R ra t

def lcuts (ndS : Nat) (x : KArgs (KView.withEnv W) ConLecheX86.Prove.F7.PropPw.LsubA) (R : SepProp) (ra : Int64)
    (t : MachineData) : Cuts ConLecheX86.Prove.F7.PropPw.LCut where
  lab | .entry => "prop_pw_lsub"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (lsubC W ndS).args x s ∧ (lsubC W ndS).acc x s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        ((KCells (KView.withEnv W) x.S x.B x.x ∗ (((x.S + 56#64) ↦₆₄ x.lim) ∗
          ((x.S + 64#64) ↦₆₄ BitVec.ofNat 64 x.φ) ∗ ((x.S + 1240#64) ↦₆₄ BitVec.ofNat 64 x.e.toNat)) ∗
          memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R))
  meas
    | .entry => fun _ => 0

/-- **The return** of `prop_pw_lsub` (its frame of three words given back to the stack area). -/
theorem ls_ret {ndS : Nat} {x : KArgs (KView.withEnv W) ConLecheX86.Prove.F7.PropPw.LsubA} {R : SepProp}
    {ra : Int64} {t s st : MachineData}
    (v : Handle) (σ' : RState) (x' : KImg (KView.withEnv W)) (φ' : Nat) {w1 w2 : BitVec 64}
    (hsp : s.regs.rsp = t.regs.rsp) (h24 : x.lo.toNat + 24 ≤ s.regs.rsp.toBitVec.toNat)
    (hrsp : st.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hM : Red.substLHF2 x.a.ci.cv.lps x.a.vs x.a.u x.σ = .ok (v, σ'))
    (hres : resLv v σ' st.noMem)
    (hrep : KRep (KView.withEnv W) x.fe x' σ') (hgeo : KGeom (KView.withEnv W) x.x x')
    (hext : x.σ.store.Ext σ'.store) (hφ : φ' ≤ x.φ) (hext_pk : ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store σ'.store x.x.img x'.img)
    (hm : st.dmem ⊨ KCells (KView.withEnv W) x.S x.B x' ∗ ((x.S + 56#64) ↦₆₄ x.lim ∗
        (x.S + 64#64) ↦₆₄ BitVec.ofNat 64 φ' ∗ (x.S + 1240#64) ↦₆₄ BitVec.ofNat 64 x.e.toNat) ∗
      memRegion x.lo ((s.regs.rsp.toBitVec - 24#64).toNat - x.lo.toNat) ∗ ((s.regs.rsp.toBitVec - 16#64) ↦₆₄ w1) ∗
      memRegion (s.regs.rsp.toBitVec - 24#64) 8 ∗ ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ w2) ∗
      (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ R) :
    lsubOut W ndS x R ra t ⟨st, ra⟩ := by
  refine rmC.out_ret _ v σ' x' φ' (by rw [hrsp, hsp]) hdf hsaved hkept ⟨hM, hres, hrep, hgeo, hext, hφ, hext_pk⟩ ?_
  rw [← hsp, frame3 h24]
  have hm' := Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_right
      (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_left (pointsTo64_memRegion _ _)))))))) hm
  simp only [KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, emp_sepConj]
  xsep hm'

set_option maxHeartbeats 1600000 in
theorem r_entry {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.PropPwLsub.code k) (ndS : Nat)
    (henv : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hls : (lvlSubstK W ndS).Meets 0 (Kraken.Labels.label! "lvl_subst"))
    (x : KArgs (KView.withEnv W) ConLecheX86.Prove.F7.PropPw.LsubA) (R : SepProp) (ra : Int64) (t : MachineData) :
    (lcuts W ndS x R ra t).Region (lsubOut W ndS x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨⟨⟨h14, h15, hregs, hrep, hφn, hφt, hlim, hneed⟩, -⟩, hfind, hlen⟩,
    ⟨hacc, -, harea⟩⟩ := hpre
  obtain ⟨hdi, hsi, hh32, hu32, hvE, hcN, hvLs, hdu, hdvs⟩ := hregs
  have hneed' : x.lo.toNat + ndS + 32 ≤ s.regs.rsp.toBitVec.toNat := hneed
  have h24 : x.lo.toNat + 24 ≤ s.regs.rsp.toBitVec.toNat := by lia
  rw [memRegion_split_below (n := 24) h24]
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 24) (by lia)
  have hok := hrep.1
  obtain ⟨hu2, hu3, hc32, hus32, hspan⟩ := const_facts hok hvE hcN hvLs
  have hB : RdOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := by rw [h15]; exact hacc.1.2.1
  have hbx : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat = x.a.h := zx32 hdi hh32
  have hr15lt := s.regs.r15.toBitVec.isLt
  simp only [Handle] at hdi hsi hh32 hu32 hspan hbx hc32 hus32
  have hrdilt := s.regs.rdi.toBitVec.isLt
  simp only [KCells, StoreCells2]
  rw [← h15]
  xrun hk
  have hrdi1 : (BitVec.setWidth 64 (x.x.img.us.getD
      ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat + 2) 0#32)).toNat = x.a.c := by
    rw [hbx]; exact unit_val hu2 hc32
  have h32 : x.lo.toNat + 32 ≤ s.regs.rsp.toBitVec.toNat := by lia
  have harea' : StackArea x.lo (s.regs.rsp.toBitVec - 24#64 - 8#64) := by
    have := harea.below (n := 32) h32
    rwa [show s.regs.rsp.toBitVec - BitVec.ofNat 64 32 = s.regs.rsp.toBitVec - 24#64 - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  have hr24 : (s.regs.rsp.toBitVec - 24#64).toNat = s.regs.rsp.toBitVec.toNat - 24 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hal' : (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0 := by lia
  refine wpS_callEnvFind W (F := ?F1) (by xtgt) henv x x.x x.σ x.φ emp x.a.c ?hmem ?h14 ?h15 ?hrdi hcN hrep ?hφ
    hacc ?harea ?hlo8 ?hal ?hdf ?hret ?hend
  case hmem =>
    simp only [KAt, KCells, StoreCells2, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
    rw [← h15, hr24]
    xent
  case h14 => exact h14
  case h15 => exact h15
  case hrdi => exact hrdi1
  case hφ => unfold fuelTop at hφt; lia
  case harea => exact harea'
  case hlo8 => rw [hr24]; lia
  case hal => exact hal'
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    have hm2 : s'.dmem ⊨ anyHeap ∗ R := by
      first
        | exact hm'
        | exact any_absorb hm'
        | exact any_absorb (any_absorb hm')
        | exact any_absorb (any_absorb (any_absorb hm'))
        | exact any_absorb (any_absorb (any_absorb (any_absorb hm')))
        | exact any_absorb (any_absorb (any_absorb (any_absorb (any_absorb hm'))))
        | exact any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb hm')))))
    exact Runs.done (Or.inl (rmC.out_end_of _ hg' hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hkept hm2))
  case hret =>
    intro s1 φ1 hφ1 hans hdi1 h91 h101 h111
    have hER := hrep.2.2.1.1
    have hEA : EnvAcc x.x.env := hacc.2.2.1
    simp only [FindAns, hfind] at hans
    change ConLecheX86.Prove.Env.CRecAt x.x.env x.a.ci s1.regs.rax.toBitVec s1.regs.rdx.toBitVec at hans
    simp only [KAt, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
    rw [show (KView.withEnv W).envCells x.S x.B x.x.env = EnvCells x.S x.x.env from rfl, ← h15]
    refine wpS_fact (φ := x.x.env.rws ≠ [] → x.x.env.rb ≠ x.x.env.eb) ?_ ?_
    · intro m hm h2
      exact rb_ne_eb (by xent) hm (ews_ne hER) h2
    intro hne
    obtain ⟨hAor, o, lim, hrax, hlimle, hcr, hgeoA⟩ := crec_facts hER hans hne
    have hAw := area_wr hEA hAor
    obtain ⟨G, hG⟩ := envCells_split_at (S := x.S) hAor
    rw [hG]
    xrun hk
    case ht =>
      xend
      exact rmC.out_end _ Exit.GiveUp.exhausted hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 (by first | rfl | exact hdf)
        hkept (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_frame hm)))))))
    rename_i hnz
    have hlen6 : o + 6 ≤ (ConLecheX86.F2.Prove.F7.areaWs x.x.env s1.regs.rdx.toBitVec).length := by
      have := hcr.1; lia
    refine wpS_mov (OpRdM.rm (rdm_hi32 (A := s1.regs.rdx.toBitVec) (j := o + 1) AddrEq.base_disp (by xent) ?hk1
      (by lia) hAw)) WrM.reg32 ?_
    case hk1 =>
      simp only [Reg64s.get64]
      rw [hrax]
      show (s1.regs.rdx.toBitVec + BitVec.ofNat 64 (8 * o) + BitVec.ofNat 64 12 - s1.regs.rdx.toBitVec).toNat = _
      rw [off_toNat (by lia)]
      lia
    xnormt
    xrun hk
    have hL := hcr.2.2.1
    have hp32 := fld32_lt ((ConLecheX86.F2.Prove.F7.areaWs x.x.env s1.regs.rdx.toBitVec).getD (o + 1) 0#64) 32
    generalize ConLecheX86.Prove.Store.fld ((ConLecheX86.F2.Prove.F7.areaWs x.x.env s1.regs.rdx.toBitVec).getD
      (o + 1) 0#64) 32 32 = p at hL hp32 ⊢
    have hY := zx_ofNat32 hp32
    have hpw := hL.1
    unfold listWords at hpw
    refine wpS_mov (OpRdM.rm (rdm_lo32 (A := s1.regs.rdx.toBitVec) (j := p) AddrEq.base_disp (by xent) ?hk2
      (by lia) hAw)) WrM.reg32 ?_
    case hk2 =>
      simp only [Reg64s.get64]
      show (s1.regs.rdx.toBitVec + BitVec.setWidth 64 (BitVec.ofNat 32 p) * 8#64 + BitVec.ofNat 64 0 -
        s1.regs.rdx.toBitVec).toNat = _
      rw [ix_toNat hY (by lia)]
      rfl
    rw [listAt_count hL]
    xnormt
    simp only [StoreCells2]
    xrun hk
    have hesi : x.x.img.us.getD ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat + 3) 0#32 =
        BitVec.ofNat 32 x.a.us := by
      rw [hbx]; exact hu3
    rw [hesi]
    have hU := zx_ofNat32 hus32
    have hrdiA : s1.regs.rdx.toBitVec + BitVec.setWidth 64 (BitVec.ofNat 32 p) * 8#64 + 4#64 =
        (ConLecheX86.Prove.F7.KLoc.env s1.regs.rdx.toBitVec (2 * p + 1)).addr s.regs.r15.toBitVec := by
      simp only [ConLecheX86.Prove.F7.KLoc.addr]; exact addr_eq hY (by lia) (by lia)
    have hrsiA : s.regs.r15.toBitVec + BitVec.setWidth 64 (BitVec.ofNat 32 x.a.us) * 4#64 + 16#64 =
        (ConLecheX86.Prove.F7.KLoc.arena (x.a.us + 4)).addr s.regs.r15.toBitVec := by
      simp only [ConLecheX86.Prove.F7.KLoc.addr]; exact addr_eq4 hU (by lia) (by lia)
    rw [hrdiA, hrsiA]
    have hn32 : x.a.ci.cv.lps.length < 2 ^ 32 := by
      rw [← hL.2.1]; unfold u32At; exact fld32_lt _ _
    have hnmin : min x.a.ci.cv.lps.length x.a.vs.length = x.a.ci.cv.lps.length := by
      rw [hlen]; exact Nat.min_self _
    have hAor' : s1.regs.rdx.toBitVec = x.x.env.eb ∨ s1.regs.rdx.toBitVec = x.x.env.rb := hAor.imp id And.left
    refine ConLecheX86.F2.Prove.F7.wpS_callKX _ (F := ?F2) (by xtgt) hls
      (KArgs.next (KView.withEnv W) x x.x x.σ φ1
        ({ ks := .env s1.regs.rdx.toBitVec (2 * p + 1),
           vs := .arena (x.a.us + 4), ksL := x.a.ci.cv.lps, vsL := x.a.vs, h := x.a.u } : ILA))
      ?hmem ?h14 ?h15 ?hregs ?hxi ?hrep ?hn ?htop ?hlo ?hneed ?hacc ?hxacc ?harea ?hal ?hdf ?hret ?hend
    case hmem =>
      simp only [KAt, KCells, StoreCells2, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, ILA.xcells,
        ConLecheX86.Prove.F7.KLoc.cells]
      rw [show (KView.withEnv W).envCells x.S x.B x.x.env = EnvCells x.S x.x.env from rfl, hG, ← h15]
      first | xent | (rw [hr24]; xent)
    case h14 => exact h14
    case h15 => exact h15
    case hregs =>
      refine ⟨⟨rfl, rfl, ?_, ?_, ?_⟩, hdu⟩
      · show (BitVec.setWidth 64 (BitVec.ofNat 32 x.a.ci.cv.lps.length)).toNat = min _ _
        rw [zx_ofNat32 hn32]; exact hnmin.symm
      · exact zx32 hsi hu32
      · exact fun v hv => hdvs v (List.mem_of_mem_take hv)
    case hxi =>
      show ConLecheX86.F2.Prove.F7.KLoc.Holds _ _ (min _ _) _ _ ∧ ConLecheX86.F2.Prove.F7.KLoc.Holds _ _ (min _ _) _ _
      rw [hnmin]
      refine ⟨env_holds x.x.img hAor' hL hlimle, ?_⟩
      rw [hlen]
      exact arena_holds hok x.x.env hvLs
    case hrep => exact hrep
    case hn => exact Nat.le_trans hφ1 hφt
    case htop => exact Nat.le_trans hφ1 hφt
    case hlo => exact hlim
    case hneed => show x.lo.toNat + ndS + 8 ≤ _; rw [hr24]; lia
    case hacc => exact hacc
    case hxacc => exact ⟨trivial, trivial⟩
    case harea => exact harea'
    case hal => exact hal'
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      have hm2 : s'.dmem ⊨ anyHeap ∗ R := by
        first
          | exact hm'
          | exact any_absorb hm'
          | exact any_absorb (any_absorb hm')
          | exact any_absorb (any_absorb (any_absorb hm'))
          | exact any_absorb (any_absorb (any_absorb (any_absorb hm')))
          | exact any_absorb (any_absorb (any_absorb (any_absorb (any_absorb hm'))))
          | exact any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb hm')))))
          | exact any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb hm'))))))
      exact Runs.done (Or.inl (rmC.out_end_of _ hg' hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hkept hm2))
    case hret =>
      intro s2 v σ2 x2 φ2 hm2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
      simp only [KAt, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, ILA.xcells,
        ConLecheX86.Prove.F7.KLoc.cells]
      xrun hk
      xend
      exact ls_ret W v σ2 x2 φ2 hsp h24 rfl (by first | rfl | exact hdf) hsaved hkept hm2 hres2 hrep2 hgeo2 hext2
        (Nat.le_trans hφ2 hφ1) hext2_pk hm

end Region

theorem prop_pw_lsub_meets [XHost] (W : KView) (ndS : Nat) :
    ∀ {k : Nat}, XInfixAt ConLecheX86.F2.Prove.F7.PropPwLsub.code k →
      ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find") →
      (lvlSubstK W ndS).Meets 0 (Kraken.Labels.label! "lvl_subst") →
      (lsubC W ndS).Meets 0 (Kraken.Labels.label! "prop_pw_lsub") := by
  intro k hk henv hls x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  simp only [lsubC, rmCF, rmCX, rmC, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, BitVec.sub_zero,
    memRegion_zero, emp_sepConj] at hmem
  exact (lcuts W ndS x R ra t).runs_label (fun | .entry => r_entry W hk ndS henv hls x R ra t) .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hmem

theorem prop_pw_lsub_meets' [XHost] (W : KView) (ndS : Nat) : PropPwLsubMeets W ndS :=
  prop_pw_lsub_meets W ndS

end ConLecheX86.F2.Prove.F7.PropPw
