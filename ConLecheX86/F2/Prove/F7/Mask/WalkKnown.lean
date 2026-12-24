import ConLecheX86.F2.Prove.F7.Mask.WalkMem
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.StepRec
import ConLecheX86.F2.Prove.Head.Defn
import ConLecheX86.F2.Prove.F7.ProjPair
import X86WP.Loop.Tactic
import ConLecheX86.F2.Store.GivenUnits

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Link ConLecheX86.Link.Head
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F7.Mask
open_if_ns ConLecheX86.Prove

namespace WKnown

section
variable {fe : EnvV} {σ σ' : RState} {h us : Handle} {L : List MV} {w : MW} {ci : CInfoH}

/-! ## The record -/

theorem constW_other (h2 : ConLecheX86.Prove.Env.ckOf ci ≠ 2) : constW fe h us L w ci σ = .ok (.q L w, σ) := by
  cases ci with
  | defnInfo cv v hint => exact absurd rfl h2
  | _ => rfl

variable {cv : CValH} {v : Handle} {hint : ConLeche.ReducibilityHint}

theorem defn_len {m : Nat} (hl : σ.store.lsLen? us = some m) (hm : m ≠ cv.lps.length) : constW fe h us L w (.defnInfo cv v hint) σ = .ok (w.no, σ) := by
  show (Red.lsLen us >>= _) σ = _
  rw [bind_val (ConLecheX86.F2.Prove.Head.lsLen_run hl), ite_eq_left hm]; rfl

theorem defn_run (hl : σ.store.lsLen? us = some cv.lps.length) : constW fe h us L w (.defnInfo cv v hint) σ = (match hint with
      | .regular _ => (pure (MNext.q L.reverse w) : RM MNext)
      | .opaque => pure w.no
      | .abbrev => projFnH v >>= abbrW fe h L w) σ := by
  show (Red.lsLen us >>= _) σ = _
  rw [bind_val (ConLecheX86.F2.Prove.Head.lsLen_run hl), ite_eq_right (by simp)]
  rcases hint with _ | _ | n
  · rfl
  · dsimp only
    refine congrFun (congrArg (fun k => projFnH v >>= k) (funext fun r => ?_)) σ
    rcases r with _ | ⟨_ | m, sn, i⟩ <;> rfl
  · rfl

/-- The value of an abbreviation that is no lambda: no projection function. -/
theorem abbr_value {vn : NodeE} (hv : σ.store.viewE? v = some vn) (hn : ∀ ty b, vn ≠ .lam ty b) (he : ∀ sn i e, vn = .proj sn i e → LiveE σ.store e) :
    (projFnH v >>= abbrW fe h L w) σ = valueW h L w σ := by
  have key : ∃ o : Option (Nat × Handle × Nat), projFnH v σ = .ok (o, σ) ∧ ∀ m sn i, o ≠ some (m + 1, sn, i) := by
    show ∃ o, (viewE v >>= _) σ = _ ∧ _
    rw [bind_val (run_view hv)]
    cases vn with
    | lam ty b => exact absurd rfl (hn ty b)
    | proj sn i e =>
      obtain ⟨en, hen⟩ := Option.isSome_iff_exists.mp (he sn i e rfl)
      dsimp only
      rw [bind_val (run_view hen)]
      cases en with
      | bvar j =>
        cases j with
        | zero => exact ⟨some (0, sn, i), rfl, by intro m sn' i' h; cases h⟩
        | succ j => exact ⟨none, rfl, by intro m sn' i' h; cases h⟩
      | _ => exact ⟨none, rfl, by intro m sn' i' h; cases h⟩
    | _ => exact ⟨none, rfl, by intro m sn' i' h; cases h⟩
  obtain ⟨o, h1, h2⟩ := key
  rw [bind_val h1]
  rcases o with _ | ⟨_ | m, sn, i⟩
  · rfl
  · rfl
  · exact absurd rfl (h2 m sn i)

end

/-! ## The equation over a step -/

section
variable {V : KView} {x : KArgs V WA} {lv : Nat} {g g' : St V} {w w' : MW} {X Y : RM MNext}

theorem step_ends {b : Bool} (H : StepIs x lv g w X) (hr : X g.σ = .ok (.ret b w', g'.σ)) : EndIs x lv g' b w' := by
  show walkM lv x.fe x.a x.σ = _
  rw [show walkM lv x.fe x.a x.σ = _ from H, bind_val hr]; rfl

theorem step_to (H : StepIs x lv g w X) (hr : X g.σ = Y g'.σ) : StepIs x lv g' w Y := by
  show walkM lv x.fe x.a x.σ = _
  rw [show walkM lv x.fe x.a x.σ = _ from H]
  exact bind_run hr

theorem step_asks {A : List MV} (H : StepIs x lv g w X) (hr : X g.σ = .ok (.q A w', g'.σ)) : RunIs x lv g' (maskAsk (maskPlaceF2 x.fe lv) A w') := by
  show walkM lv x.fe x.a x.σ = _
  rw [show walkM lv x.fe x.a x.σ = _ from H, bind_val hr]; rfl

theorem walk_noWait (H : WalkS x lv g w) : g.ws.getD 3 0#64 ≠ 0#64 ↔ w.wait = true := by
  obtain ⟨h1, h2⟩ := H.area.wait
  rw [h1, h2]; simp

end

/-- The tag of a live node, as the byte that is compared. -/
theorem tag_byte {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Handle} {v : NodeE} (hv : st.viewE? h = some v) :
    BitVec.setWidth 8 (img.us.getD h 0#32) = BitVec.ofNat 8 (tagOf (.e v)) := by
  have h1 := (live_facts2 hok hv).1
  have h2 : tagOf (.e v) < 256 := by cases v <;> simp [tagOf]
  unfold ConLecheX86.Prove.Store.fld at h1
  rw [ConLecheX86.Prove.Store.toNat_hdrAtU] at h1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have h3 : (img.us.getD h 0#32).toNat = (img.us.getD h 0).toNat := rfl
  omega

theorem lam_of_tag {v : NodeE} (h : tagOf (.e v) = 6) : ∃ ty b, v = .lam ty b := by
  cases v <;> simp [tagOf] at h ⊢

end WKnown

open WKnown

attribute [local xside] rdA rdAhi rdAlo wrA

set_option maxHeartbeats 4000000 in
theorem r_known [XHost] (W : KView) {k : Nat} (hk : XInfixAt code k) (np lv : Nat) (x : KArgs (KView.withEnv W) WA) (R : SepProp) (ra : Int64) (t : MachineData)
    (g : St (KView.withEnv W)) (w : MW) (h : Handle) (L : List MV) (c us : Handle) (ci : CInfoH) :
    (cuts W np lv x R ra t).Region ((walkC (KView.withEnv W) walkM np lv).Outcome 0 x R ra t) (.known g w h L c us ci) := by
  obtain ⟨O, hO⟩ : ∃ O, O = (walkC (KView.withEnv W) walkM np lv).Outcome 0 x R ra t := ⟨_, rfl⟩
  rw [← hO]
  xenter hk
  obtain ⟨hF, hB, hcst, h11, hdx, h8, hf, hnr, hS⟩ := hpre
  have hok := hF.rep.1
  have hcap : g.xi.img.us.length ≤ 2 ^ 32 := by rw [hok.arena.len]; exact hok.wf2.cap_le
  obtain ⟨-, -, -, hend, ht32⟩ := live_facts2 hok hcst
  obtain ⟨⟨vN, hvN⟩, ⟨lus, hlus⟩, hn32, hus32, hpk⟩ := ConLecheX86.Hand.Prove.F7.ProjLazy.UW.viewE_const2 hok hcst
  have hu8 : (Node.e (NodeE.const c us)).units = 8 := by simp [Node.units, Node.small, Node.words]
  have hn4 := ConLecheX86.F2.Prove.Env.name_word_lt_nat hok hvN
  have hBu := hF.units
  have hbx := hB.rbx
  have hb3 : s.regs.rbx.toBitVec.toNat + 3 < g.xi.img.us.length := by omega
  have hd4 : s.regs.rdx.toBitVec.toNat + 4 < g.xi.img.us.length := by omega
  have henv := @id (ConLecheX86.F2.Prove.Env.EnvRep g.σ.store x.fe g.xi.img g.xi.env) hF.rep.2.2.1.rep
  obtain ⟨hl0, hl1⟩ := ConLecheX86.F2.Prove.Head.link_found henv hvN
  obtain ⟨ci', hf', hfv, hcr⟩ := hl1 fun h0 => by rw [hl0 h0] at hf; cases hf
  obtain rfl : ci' = ci := Option.some.inj (hf'.symm.trans hf)
  have hacc := hF.kacc
  have hrdE : RdOK g.xi.env.eb (8 * g.xi.env.ews.length) := RdOK.of_wr hacc.2.2.1.1
  obtain ⟨o, ho⟩ : ∃ o, (g.xi.img.us.getD (c + 4) 0#32).toNat = o := ⟨_, rfl⟩
  rw [ho] at hcr
  have ho6 := hcr.1
  have hetl := henv.et_le
  have hcapE := henv.ews_cap
  have hgeo := henv.eb_geom.2
  have hob : (BitVec.setWidth 64 (g.xi.img.us.getD (s.regs.rdx.toBitVec.toNat + 4) 0#32)).toNat = o := by
    rw [hdx, BitVec.toNat_setWidth, ho]; omega
  rw [← h8] at hrdE hgeo
  obtain ⟨MM, hMM⟩ : ∃ MM, MM = MemF (KView.withEnv W) x R ra t g s.regs.rsp.toBitVec := ⟨_, rfl⟩
  have hback : ∀ m', m' ⊨ MemF (KView.withEnv W) x R ra t g s.regs.rsp.toBitVec → m' ⊨ MM := by rw [hMM]; exact fun _ h => h
  clear hmem
  simp only [Cut.mem, MemF, KCells, StoreCells2] at hback ⊢
  rw [show (KView.withEnv W).envCells x.S x.B g.xi.env = ConLecheX86.Prove.Env.EnvCells x.S g.xi.env from rfl] at hback ⊢
  simp only [ConLecheX86.Prove.Env.EnvCells] at hback ⊢
  rw [← hF.r15, ← h8] at hback ⊢
  refine ConLecheX86.F2.Store.Given.wpS_units (B := s.regs.r15.toBitVec) (us := g.xi.img.us) (by xent) hBu (fun hUk => ?_)
  obtain ⟨rk4, ak4⟩ := hUk.unit s.regs.rdx.toBitVec 16 4 rfl hd4
  xstep 3
  clear rk4 ak4
  obtain ⟨ob, eob⟩ : ∃ ob, BitVec.setWidth 64 (g.xi.img.us.getD (s.regs.rdx.toBitVec.toNat + 4) 0#32) = ob := ⟨_, rfl⟩
  rw [eob] at hob
  rw [eob]
  have hobl : ob.toNat < g.xi.env.ews.length := by omega
  have hobl1 : ob.toNat + 1 < g.xi.env.ews.length := by omega
  have hobl2 : ob.toNat + 2 < g.xi.env.ews.length := by omega
  have hkind := ConLecheX86.Prove.Env.CRecOK.kind hcr
  unfold ConLecheX86.Prove.Env.kindOf at hkind
  rw [← hob] at hkind hcr
  obtain ⟨w0, hw0⟩ : ∃ w0, g.xi.env.ews.getD ob.toNat 0#64 = w0 := ⟨_, rfl⟩
  have hw0' : g.xi.env.ews.getD ob.toNat 0 = w0 := hw0
  rw [hw0'] at hkind
  rw [hw0]
  have hk8 : BitVec.setWidth 8 w0 = BitVec.ofNat 8 (ConLecheX86.Prove.Env.ckOf ci') := by
    have h1 := ConLecheX86.F2.Prove.F7.Step.kh8 w0
    rw [hkind] at h1
    rw [← h1]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth]; omega
  have hck : ConLecheX86.Prove.Env.ckOf ci' < 256 := by cases ci' <;> simp [ConLecheX86.Prove.Env.ckOf]
  xstep 2
  ·
    rename_i hk2
    have h2 : ConLecheX86.Prove.Env.ckOf ci' ≠ 2 := by
      intro e; rw [hk8, e] at hk2; exact absurd hk2 (by decide)
    xcut (.q g w L .loop)
    · exact ⟨hF.same, hB.toArgS.regs, step_asks hS (constW_other h2)⟩
    · show m ⊨ MemF (KView.withEnv W) x R ra t g s.regs.rsp.toBitVec
      rw [← hMM]; exact hback _ hm
    · show 100 < w.steps * 2 ^ 40 + 2 ^ 35
      omega
  · rename_i hk2
    have h2 : ConLecheX86.Prove.Store.fld (g.xi.env.ews.getD ob.toNat 0#64) 0 8 = 2 := by
      rw [hw0, hkind]
      rw [hk8] at hk2
      have := congrArg BitVec.toNat hk2
      simp only [BitVec.toNat_ofNat] at this
      omega
    obtain ⟨cv, v, hint, pl, rfl, hD⟩ := ConLecheX86.F2.Prove.F7.Step.rec_defn hcr hetl h2
    have hval := ConLecheX86.F2.Prove.F7.Step.defn_val hcr
    have hlx : LiveE g.σ.store v := ConLecheX86.Prove.F7.liveE_of_decodeE (hF.rep.2.2.1.decs.val hfv rfl)
    obtain ⟨vn, hvn⟩ := Option.isSome_iff_exists.mp hlx
    obtain ⟨-, -, -, hvend, hv32⟩ := live_facts2 hok hvn
    have hvu := Node.units_pos (.e vn)
    have hcode := hD.code
    rw [hw0] at hcode h2
    have hhalf := ConLecheX86.F2.Prove.F7.Step.kh32 h2 hcode
    have hh2 : ConLecheX86.F2.Prove.F7.Step.hcode hint ≤ 2 := by cases hint <;> simp [ConLecheX86.F2.Prove.F7.Step.hcode]
    obtain ⟨hls1, hls2, hls3⟩ := ConLecheX86.Hand.Prove.F7.ProjLazy.UW.viewLs_len2 hok hlus
    have hls4 := ConLecheX86.Hand.Prove.F7.ProjLazy.UW.viewLs_len_lt2 hok hlus
    have hlus' : g.σ.store.lsLen? us = some lus.length := by simp only [Store.lsLen?, hlus, Option.map_some]
    obtain ⟨rk3, ak3⟩ := hUk.unit s.regs.rbx.toBitVec 12 3 rfl hb3
    xstep 2
    clear rk3 ak3
    obtain ⟨ub, eub⟩ : ∃ ub, BitVec.setWidth 64 (g.xi.img.us.getD (s.regs.rbx.toBitVec.toNat + 3) 0#32) = ub := ⟨_, rfl⟩
    obtain ⟨pb, epb⟩ : ∃ pb, BitVec.setWidth 64 (BitVec.setWidth 32 (g.xi.env.ews.getD (ob.toNat + 1) 0#64 >>> 32)) = pb := ⟨_, rfl⟩
    rw [eub, epb]
    have hub : ub.toNat = us := by rw [← eub, hbx]; exact ConLecheX86.Hand.Prove.F7.ProjLazy.UW.zext_unit (ConLecheX86.Hand.Prove.F7.ProjLazy.UW.unit_hi_pack hpk hn32 hus32)
    have hpb : pb.toNat = pl := by rw [← epb, ConLecheX86.Prove.F7.UnfoldDef.hi32_fld]; exact hD.list
    have hpbl : pb.toNat < g.xi.env.ews.length := by have := hD.list_in; omega
    have hubl' : ub.toNat + 8 / 4 + 1 < g.xi.img.us.length := by rw [hub]; exact ConLecheX86.Hand.Prove.F7.ProjLazy.UW.lsb_of hls2 hls3
    have hubl : ub.toNat + 2 + 1 < g.xi.img.us.length := hubl'
    xstep 1
    rw [ConLecheX86.F2.Prove.F7.Step.idx8 (r := pb) rfl (by omega)]
    obtain ⟨lb, elb⟩ : ∃ lb, BitVec.setWidth 64 (BitVec.setWidth 32 (g.xi.env.ews.getD pb.toNat 0#64)) = lb := ⟨_, rfl⟩
    rw [elb]
    have hlb : lb.toNat = cv.lps.length := by rw [← elb, ConLecheX86.Prove.F7.UnfoldDef.lo32_fld, hpb]; exact hD.count
    obtain ⟨vb, evb⟩ : ∃ vb, BitVec.setWidth 64 (BitVec.setWidth 32 (g.xi.env.ews.getD (ob.toNat + 2) 0#64 >>> 32)) = vb := ⟨_, rfl⟩
    have hvb : vb.toNat = v := by rw [← evb, ConLecheX86.Prove.F7.UnfoldDef.hi32_fld]; exact hval
    have hvbl : vb.toNat < g.xi.img.us.length := by omega
    have hlen : u64At g.xi.img.us (ub.toNat + 2) = BitVec.ofNat 64 lus.length := by rw [hub]; exact hls1
    have hlen64 : (u64At g.xi.img.us (ub.toNat + 2)).toNat = lus.length := by rw [hlen, BitVec.toNat_ofNat]; omega
    have hMem : ∀ {m' : DataMem}, m' ⊨ MM → m' ⊨ MemF (KView.withEnv W) x R ra t g s.regs.rsp.toBitVec := fun h => by rw [← hMM]; exact h
    have hno : ∀ {s' : MachineData}, PreF (KView.withEnv W) np lv x t g s' → constW x.fe h us L w (.defnInfo cv v hint) g.σ = .ok (w.no, g.σ) →
        Cut.pre W np lv x t (.no g w) s' := fun hF' h' => ⟨hF', walk_noWait hB.toWalkS, step_ends (b := false) hS h'⟩
    have hcodeN : (BitVec.setWidth 32 (BitVec.setWidth 16 w0)).toNat = 2 + 256 * ConLecheX86.F2.Prove.F7.Step.hcode hint := by
      rw [hhalf, BitVec.toNat_ofNat]; omega
    obtain ⟨rk2, ak2⟩ := hUk.pair ub 8 2 rfl hubl
    xstep 2
    clear rk2 ak2
    ·
      rename_i hne
      have hm' : lus.length ≠ cv.lps.length := by
        intro e
        exact beq_eq_false_iff_ne.mp hne (BitVec.eq_of_toNat_eq (by rw [hlen64, hlb, e]))
      xcut (.no g w)
      · exact hno hF.same (defn_len hlus' hm')
      · exact hMem (hback _ hm)
      · show 2 < w.steps * 2 ^ 40 + 2 ^ 35
        omega
    rename_i hne
    have hl : g.σ.store.lsLen? us = some cv.lps.length := by rw [hlus', ← hlen64, hne, hlb]
    have hrun := defn_run (fe := x.fe) (h := h) (L := L) (w := w) (v := v) (hint := hint) hl
    xstep 2
    ·
      rename_i h514
      rw [h514] at hcodeN
      obtain ⟨n, rfl⟩ : ∃ n, hint = .regular n := by
        cases hint with
        | regular n => exact ⟨n, rfl⟩
        | _ => exact absurd hcodeN (by decide)
      xcut (.qlast g w L .loop)
      · exact ⟨hF.same, hB.toArgS.regs, step_asks hS hrun⟩
      · exact hMem (hback _ hm)
      · show 100 < w.steps * 2 ^ 40 + 2 ^ 35
        omega
    rename_i h514
    xstep 2
    ·
      rename_i h258
      have hrun' : constW x.fe h us L w (.defnInfo cv v hint) g.σ = .ok (w.no, g.σ) := by
        cases hint with
        | regular n => exact absurd (hhalf.trans rfl) (beq_eq_false_iff_ne.mp h514)
        | «abbrev» => exact absurd (hhalf.trans rfl) (beq_eq_false_iff_ne.mp h258)
        | _ => exact hrun
      xcut (.no g w)
      · exact hno hF.same hrun'
      · exact hMem (hback _ hm)
      · show 2 < w.steps * 2 ^ 40 + 2 ^ 35
        omega
    rename_i h258
    rw [h258] at hcodeN
    obtain rfl : hint = .abbrev := by
      cases hint with
      | «abbrev» => rfl
      | regular n => exact absurd hcodeN (by simp [ConLecheX86.F2.Prove.F7.Step.hcode])
      | _ => exact absurd hcodeN (by decide)
    have htagv := tag_byte hok hvn
    xstep 1
    rw [evb]
    obtain ⟨rkv, akv⟩ := hUk.tag vb hvbl
    xrun hk
    ·
      rename_i h6
      have hnl : ∀ ty b, vn ≠ .lam ty b := by
        rintro ty b rfl
        rw [hvb, htagv] at h6; exact absurd h6 (by simp [tagOf])
      xcut (.value g w h L c us)
      · exact ⟨hF.same, hB.regs, hcst, step_to hS (hrun.trans (abbr_value hvn hnl fun sn i e he => (ConLecheX86.F2.Prove.F7.ProjPair.proj_facts hok (he ▸ hvn)).2.2.1))⟩
      · exact hMem (hback _ hm)
      · show w.steps * 2 ^ 40 + 2 ^ 33 < w.steps * 2 ^ 40 + 2 ^ 35
        omega
    ·
      rename_i h6
      have hlam : ∃ ty b, vn = .lam ty b := by
        refine lam_of_tag ?_
        rw [hvb, htagv] at h6
        have h1 := congrArg BitVec.toNat h6
        have h2 : tagOf (.e vn) < 256 := by cases vn <;> simp [tagOf]
        simp only [BitVec.toNat_ofNat] at h1
        omega
      obtain ⟨ty, b, rfl⟩ := hlam
      xcut (.peel g w h L c us v 0 v)
      · exact ⟨hF.same, hB.regs, hcst, h11, hvb, rfl, ⟨ty, b, hvn⟩, hv32, ⟨v + 1, Nat.lt_succ_self _, rfl⟩, step_to hS hrun⟩
      · exact hMem (hback _ hm)
      · show w.steps * 2 ^ 40 + (2 ^ 34 + v) < w.steps * 2 ^ 40 + 2 ^ 35
        have : v < 2 ^ 32 := hv32
        omega

end ConLecheX86.F2.Prove.F7.Mask
