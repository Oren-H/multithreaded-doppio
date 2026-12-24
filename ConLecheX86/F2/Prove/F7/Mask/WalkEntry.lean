import ConLecheX86.F2.Prove.F7.Mask.WalkMem
import ConLecheX86.F2.Prove.F7.WcallK2
import ConLecheX86.F2.Models.Head.Keeps
import ConLecheX86.Hand.Prove.Walk.LbrApp
import ConLecheX86.Hand.Prove.F7.DefeqLazyCuts
import ConLecheX86.F2.Store.GivenUnits

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Link ConLecheX86.Link.Head
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F7.Mask
open_if_ns ConLecheX86.Prove

attribute [local xside] rdA rdAhi rdAlo wrA

/-! ## Facts of the nodes -/

/-- An application's function: the unit that holds it, and what is known of it. -/
theorem fn_units {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h f a : Nat} (hv : st.viewE? h = some (.app f a)) :
    img.us.getD (h + 1) 0#32 = BitVec.ofNat 32 f ∧ f < h ∧ h + 2 < img.us.length ∧ h < 2 ^ 32 ∧ LiveE st f ∧ st.lbr f ≤ st.lbr h := by
  obtain ⟨-, hF, -, hsp, h32⟩ := live_facts2 hok hv
  obtain ⟨hf, -, hlf, -⟩ := ConLecheX86.F2.Prove.F5.Spine.app_kids hok.wf hv
  have hu : (Node.e (NodeE.app f a)).units = 3 := rfl
  exact ⟨hF.1, hf, by lia, h32, hlf, by rw [ConLecheX86.Hand.Prove.Walk.LbrApp.lbr_app hok.wf hv]; exact Nat.le_max_left _ _⟩

/-- A live node is not 0. -/
theorem live_ne0 {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} (hl : LiveE st h) : h ≠ 0 := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hl
  have := (handle_bounds hok.wf (ConLecheX86.Prove.F5.Spine.node_of_viewE hv)).1
  intro h0; rw [h0] at this; exact absurd this (by decide)

theorem app_of5 {v : NodeE} (h : tagOf (.e v) = 5) : ∃ f a, v = .app f a := by
  cases v <;> simp [tagOf] at h <;> exact ⟨_, _, rfl⟩

theorem bvar_of1 {v : NodeE} (h : tagOf (.e v) = 1) : ∃ i, v = .bvar i := by
  cases v <;> simp [tagOf] at h <;> exact ⟨_, rfl⟩

theorem ne_app {v : NodeE} (h : tagOf (.e v) ≠ 5) : ∀ f a, v ≠ .app f a := by rintro f a rfl; exact h rfl

theorem ne_bvar {v : NodeE} (h : tagOf (.e v) ≠ 1) : ∀ i, v ≠ .bvar i := by rintro i rfl; exact h rfl

section
variable {V : KView} {x : KArgs V WA} {lv : Nat} {g : St V} {w : MW}

/-- The word `wait` while the walk goes on. -/
theorem WalkS.wait_iff (H : WalkS x lv g w) : g.ws.getD 3 0#64 ≠ 0#64 ↔ w.wait = true := by
  rw [H.area.wait.1, H.area.wait.2]; simp

end

theorem code_le (o : Option ConLeche.PropWhen) : pwCode o ≤ 2 := by
  cases o with
  | none => exact Nat.zero_le _
  | some pw => simp only [pwCode]; split <;> lia

/-- `prop_pw`'s answer by its code. -/
theorem code_lt {o : Option ConLeche.PropWhen} (h : pwCode o < 1) : o.map (·.isProp) = none := by
  cases o with
  | none => rfl
  | some pw => simp only [pwCode] at h; split at h <;> lia

theorem code_gt {o : Option ConLeche.PropWhen} (h : 1 < pwCode o) : o.map (·.isProp) = some true := by
  cases o with
  | none => simp [pwCode] at h
  | some pw =>
    simp only [pwCode] at h
    split at h
    · rename_i hp; simp [hp]
    · lia

theorem code_one {o : Option ConLeche.PropWhen} (h : pwCode o = 1) : o.map (·.isProp) = some false := by
  cases o with
  | none => simp [pwCode] at h
  | some pw =>
    simp only [pwCode] at h
    split at h
    · lia
    · rename_i hp; simp [hp]

section
variable {V : KView} {x : KArgs V WA} {lv : Nat} {g : St V} {w : MW}

/-- **A store into this head's frame** keeps the walk's words and what stood before the call. -/
theorem WalkS.set (H : WalkS x lv g w) {j : Nat} (h1 : frameAt lv ≤ j) (h2 : j < frameAt lv + 32) (y : BitVec 64) : WalkS x lv { g with ws := g.ws.set j y } w := by
  have hf : 1792 ≤ frameAt lv := by unfold frameAt; lia
  have hcap : maskEnvCap = 1787 := rfl
  have hnx := H.area.nx.2
  have hx := H.nx
  obtain ⟨hA, hn, hK⟩ := H
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hA
  obtain ⟨k1, k2, k3, k4⟩ := hK
  refine ⟨⟨(List.length_set ..).trans a1, ⟨(getD_set_ne y (by lia)).trans a2.1, a2.2⟩, ⟨(getD_set_ne y (by lia)).trans a3.1, a3.2⟩,
    ⟨(getD_set_ne y (by lia)).trans a4.1, a4.2⟩, ⟨(getD_set_ne y (by lia)).trans a5.1, a5.2⟩, (getD_set_ne y (by lia)).trans a6, a7⟩, hn,
    (List.length_set ..).trans k1, (getD_set_ne y (by lia)).trans k2, fun i h3 h4 => (getD_set_ne y (by lia)).trans (k3 i h3 h4),
    fun i h3 => (getD_set_ne y (by unfold frameAt at h2 h3; lia)).trans (k4 i h3)⟩

/-- The environment stays over a store into the frame. -/
theorem EnvR.set {M : Nat} {st : Store} {ws : List (BitVec 64)} {A a : BitVec 64} {nx : Nat} {E : List MV} (h : EnvR M st ws A a nx E) (hn : nx ≤ maskEnvCap) {j : Nat}
    (h1 : 1792 ≤ j) (y : BitVec 64) : EnvR M st (ws.set j y) A a nx E :=
  h.keep (LKeep.refl st) (Nat.le_refl _) fun i _ h3 => getD_set_ne y (by have : maskEnvCap = 1787 := rfl; lia)

theorem holes_length (m : Nat) : (maskHoles m).length = m := by simp [maskHoles]

theorem holes_get {m i : Nat} (h : i < (maskHoles m).length) : (maskHoles m)[i] = .hole i := by simp [maskHoles]

/-- The word of the open argument `i`, as the loop makes it. -/
theorem hole_sum (i : Nat) : BitVec.ofNat 64 (2 ^ (32 + i)) + BitVec.ofNat 64 (2 ^ 63 + i * 2 ^ 48) = holeW i := by
  rw [← BitVec.ofNat_add, holeW, Nat.add_comm]

theorem pow_dbl (i : Nat) : BitVec.ofNat 64 (2 ^ (32 + i)) + BitVec.ofNat 64 (2 ^ (32 + i)) = BitVec.ofNat 64 (2 ^ (32 + (i + 1))) := by
  rw [← BitVec.ofNat_add, ← Nat.two_mul, ← Nat.pow_succ']; rfl

theorem num_step (i : Nat) : BitVec.ofNat 64 (2 ^ 63 + i * 2 ^ 48) + BitVec.ofNat 64 (2 ^ 48) = BitVec.ofNat 64 (2 ^ 63 + (i + 1) * 2 ^ 48) := by
  rw [← BitVec.ofNat_add, Nat.add_mul, Nat.one_mul, Nat.add_assoc]

end

/-- The heads that are asked about, by their tags. -/
theorem asked_tag {v : NodeE} : asked v = true ↔ tagOf (.e v) = 4 ∨ tagOf (.e v) = 2 ∨ tagOf (.e v) = 11 := by
  cases v <;> simp [asked, tagOf]

section
variable [XHost] (W : KView) {k : Nat} (hk : XInfixAt code k) (np lv : Nat) (x : KArgs (KView.withEnv W) WA) (R : SepProp) (ra : Int64) (t : MachineData)
include hk

set_option maxHeartbeats 4000000 in
theorem r_standsh {npw : Nat} (hnp : npw ≤ np) (hpw : (propPwC W npw).Meets 0 (Kraken.Labels.label! "prop_pw")) (g : St (KView.withEnv W)) (h : Handle) :
    (cuts W np lv x R ra t).Region ((walkC (KView.withEnv W) walkM np lv).Outcome 0 x R ra t) (.standsh g h) := by
  xenter hk
  obtain ⟨hP, hH, hdi, hlive, hM⟩ := hpre
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hlive
  have hok := hP.rep.1
  have hsf := viewE_span hok hv
  simp only [Handle] at hsf
  have hB := hP.units
  have hcap32 : g.xi.img.us.length ≤ 2 ^ 32 := by rw [hok.arena.len]; exact hok.wf2.cap_le
  have hdf := hP.df
  have hix : s.regs.rdi.toBitVec.toNat < g.xi.img.us.length := by lia
  obtain ⟨Mm, hMm⟩ : ∃ Mm, Mm = MemF (KView.withEnv W) x R ra t g s.regs.rsp.toBitVec := ⟨_, rfl⟩
  have hMm' := hMm
  rw [memF_split, ← hP.r15] at hMm'
  show wpS _ _ _ _ (Satisfies (MemF (KView.withEnv W) x R ra t g s.regs.rsp.toBitVec))
  rw [← hMm, hMm']
  xrun hk
  case ht =>
    have h4 := ReduceNat.tag32_ne (c := 4#32) hok.arena hv (by rw [← hdi]; assumption)
    have h2 := ReduceNat.tag32_ne (c := 2#32) hok.arena hv (by rw [← hdi]; assumption)
    have h11 := ReduceNat.tag32_ne (c := 11#32) hok.arena hv (by rw [← hdi]; assumption)
    have ha : asked v = false := by
      cases hc : asked v with
      | false => rfl
      | true =>
        rcases asked_tag.1 hc with e | e | e
        · exact absurd e h4
        · exact absurd e h2
        · exact absurd e h11
    xcut (.no g x.a.w)
    · exact ⟨hP.same, hH.wait_iff, hM.trans (headW_other hv ha)⟩
    · show _ ⊨ MemF _ x R ra t g s.regs.rsp.toBitVec
      rw [← hMm, hMm']; exact hm
    · show 2 < 2 ^ 57; lia
  all_goals
    have ha : asked v = true := by
      refine asked_tag.2 ?_
      first
      | exact .inl (ReduceNat.tag32_eq (c := 4#32) hok.arena hv (by rw [← hdi]; assumption))
      | exact .inr (.inl (ReduceNat.tag32_eq (c := 2#32) hok.arena hv (by rw [← hdi]; assumption)))
      | exact .inr (.inr (ReduceNat.tag32_eq (c := 11#32) hok.arena hv (by rw [← hdi]; assumption)))
    xcallK2 hpw with (ConLecheX86.F2.Prove.F7.KArgs.next (KView.withEnv W) x g.xi g.σ g.φ (⟨h⟩ : HE)) (frame := F1)
    case hmem =>
      refine entails_trans (Entails.of_eq hMm'.symm) (entails_trans (Entails.of_eq hMm) ?_)
      simp only [MemF, KAt]
      xent
    case h14 => exact hP.r14
    case h15 => exact hP.r15
    case hregs => exact ⟨hdi, hlive⟩
    case hrep => exact hP.rep
    case hn => exact hP.fuel
    case htop => exact hP.fuel
    case hlo => exact hP.lim
    case hneed => exact hP.callee hnp
    case hacc => exact hP.kacc
    case hxacc => trivial
    case harea => exact hP.area
    case hal => exact hP.al
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      exact Runs.done (Or.inl (out_end hg' hP.e14 hP.e15 hP.kept (by xanyL hm')))
    case hret =>
    intro s1 o σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hpk1
    have hrx : s1.regs.rax.toBitVec.toNat = pwCode o := hres1
    have hP1 := hP.step hrep1 hgeo1 hext1 hφ1 hpk1
    have hM1 : walkM lv x.fe x.a x.σ = recW x.fe lv x.a.t x.a.V x.a.w (o.map (·.isProp)) σ1 :=
      (hM.trans (headW_asked hv ha)).trans (bind_val (known_run hm1))
    have hlow : (BitVec.setWidth 32 s1.regs.rax.toBitVec).toNat = pwCode o := by
      have hle := code_le o
      rw [BitVec.toNat_setWidth, hrx]; lia
    simp only [KAt]
    xrun hk
    ·
      rename_i hc
      rw [BitVec.ult, hlow, decide_eq_true_eq] at hc
      rw [code_lt hc] at hM1
      xcut (.no { g with σ := σ1, xi := x1, φ := φ1 } x.a.w)
      · exact ⟨hP1.same (hdf := hdf.symm), hH.wait_iff, hM1⟩
      · simp only [Cut.mem, MemF]; xsep hm
      · show 2 < 2 ^ 57; lia
    ·
      rename_i hc
      rw [BitVec.ult, hlow, decide_eq_true_eq] at hc
      rw [code_gt hc] at hM1
      xcut (.yes { g with σ := σ1, xi := x1, φ := φ1 } x.a.w)
      · exact ⟨hP1.same (hdf := hdf.symm), hH.toWalkS.keep, hM1⟩
      · simp only [Cut.mem, MemF]; xsep hm
      · show 2 < 2 ^ 57; lia
    ·
      rename_i hc1 hc2
      rw [BitVec.ult, hlow, decide_eq_false_iff_not] at hc1 hc2
      rw [code_one (o := o) (by have e : (1#32).toNat = 1 := rfl; lia)] at hM1
      have hst := hH.area.steps.2
      have hms : maskSteps = 1024 := rfl
      xcut (.disp { g with σ := σ1, xi := x1, φ := φ1 } x.a.w x.a.t x.a.V [] .loop)
      · exact ⟨hP1.same (hdf := hdf.symm), hH.keep hext1, hM1⟩
      · simp only [Cut.mem, MemF]; xsep hm
      · show x.a.w.steps * 2 ^ 40 + 2 ^ 20 < 2 ^ 57; lia

set_option maxHeartbeats 4000000 in
theorem r_standsl (g : St (KView.withEnv W)) (n : Nat) (u : Handle) (E : List MV) :
    (cuts W np lv x R ra t).Region ((walkC (KView.withEnv W) walkM np lv).Outcome 0 x R ra t) (.standsl g n u E) := by
  xenter hk
  obtain ⟨hP, hH, hdi, hlive, hlb, ⟨f, a, hv⟩, hE, hM⟩ := hpre
  have hok := hP.rep.1
  obtain ⟨huf, hfu, hul, hu32, hlf, hlbf⟩ := fn_units hok hv
  obtain ⟨vf, hvf⟩ := Option.isSome_iff_exists.1 hlf
  try simp only [Handle] at hdi hfu hul hu32
  have hsf := viewE_span hok hvf
  simp only [Handle] at hsf
  have hB := hP.units
  have hcap32 : g.xi.img.us.length ≤ 2 ^ 32 := by rw [hok.arena.len]; exact hok.wf2.cap_le
  have hdf := hP.df
  have hix : s.regs.rdi.toBitVec.toNat + 1 < g.xi.img.us.length := by lia
  obtain ⟨F, hF⟩ : ∃ F, BitVec.setWidth 64 (g.xi.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32) = F := ⟨_, rfl⟩
  have hFn : F.toNat = f := by
    rw [← hF, hdi, huf]
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; lia
  have hixF : F.toNat < g.xi.img.us.length := by lia
  have hn1 : 1 ≤ n := by
    rcases hE with ⟨-, h⟩ | ⟨top, -, -, h, h5, -⟩ <;> lia
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by lia⟩
  have hAn : Red.appFnS g.σ.store u = Red.appFnS g.σ.store f := ConLecheX86.F2.Prove.F5.Spine.appFnS_app hv hfu
  obtain ⟨Mm, hMm⟩ : ∃ Mm, Mm = MemF (KView.withEnv W) x R ra t g s.regs.rsp.toBitVec := ⟨_, rfl⟩
  have hMm' := hMm
  rw [memF_split, ← hP.r15] at hMm'
  show wpS _ _ _ _ (Satisfies (MemF (KView.withEnv W) x R ra t g s.regs.rsp.toBitVec))
  rw [← hMm, hMm']
  clear huf
  xstep 2
  rw [hF]
  refine ConLecheX86.F2.Store.Given.wpS_units (B := s.regs.r15.toBitVec) (us := g.xi.img.us) (by xent) hB (fun hUs => ?_)
  obtain ⟨rsF, asF⟩ := hUs.tag F hixF
  xstep 4
  ·
    rename_i hc
    obtain ⟨f', a', rfl⟩ := app_of5 (ReduceNat.tag8_eq (c := 5#8) hok.arena hvf (by rw [← hFn]; exact hc))
    xcut (.standsl g (n' + 1) f E)
    · exact ⟨hP.same, hH.regs, hFn, hlf, Nat.le_trans hlbf hlb, ⟨f', a', hvf⟩, hE, hM.trans (bind_run (head_app hAn))⟩
    · show _ ⊨ MemF _ x R ra t g s.regs.rsp.toBitVec
      rw [← hMm, hMm']; exact hm
    · show 2 ^ 58 + ((n' + 1) * 2 ^ 33 + f) < 2 ^ 58 + ((n' + 1) * 2 ^ 33 + u); lia
  ·
    rename_i hc5 hc1
    have h5 := ReduceNat.tag8_ne (c := 5#8) hok.arena hvf (by rw [← hFn]; exact hc5)
    have h1 := ReduceNat.tag8_ne (c := 1#8) hok.arena hvf (by rw [← hFn]; exact hc1)
    have hhd := hAn.trans (ConLecheX86.F2.Prove.F5.Spine.appFnS_other hvf (ne_app h5))
    xcut (.standsh g f)
    · exact ⟨hP.same, hH.regs, hFn, hlf, hM.trans (bind_val (head_self hhd hvf (ne_bvar h1)))⟩
    · show _ ⊨ MemF _ x R ra t g s.regs.rsp.toBitVec
      rw [← hMm, hMm']; exact hm
    · show 2 ^ 57 < 2 ^ 58 + ((n' + 1) * 2 ^ 33 + u); lia
  rename_i hc5 hc1
  obtain ⟨i, rfl⟩ := bvar_of1 (ReduceNat.tag8_eq (c := 1#8) hok.arena hvf (by rw [← hFn]; exact hc1))
  have hhd := hAn.trans (ConLecheX86.F2.Prove.F5.Spine.appFnS_other hvf (by rintro _ _ ⟨⟩))
  obtain ⟨hiw, hi16, hil⟩ := ConLecheX86.F2.Prove.F7.Infer.Body.App.bvar_facts hok hvf
  have hcap : maskEnvCap = 1787 := rfl
  have hsat : satLbr = 65535 := rfl
  have hnx := hH.area.nx.2
  have hM16 := hH.area.row.2.2
  have hEl : E.length ≤ 1787 := by
    rcases hE with ⟨rfl, -⟩ | ⟨top, -, h, -, h5, -⟩
    · exact Nat.zero_le _
    · lia
  have hlbi := ConLecheX86.Link.Head.lbr_bvar hok.wf hvf (by lia)
  have hiE : i < E.length := by lia
  rcases hE with ⟨rfl, -⟩ | ⟨top, ha, htn, hn3, h5, hV⟩
  · exact absurd hiE (Nat.not_lt_zero _)
  have hVi := hV i hiE
  obtain ⟨X, hX⟩ : ∃ X, g.ws.getD (top - 1 - i) 0#64 = X := ⟨_, rfl⟩
  rw [hX] at hVi
  have hAt := (env_at ha (show i < top by lia) (by lia)).1
  have hJ : top - 1 - i < g.ws.length := by rw [hP.len]; lia
  have hidx : F.toNat + 3 < g.xi.img.us.length := by lia
  rw [← hFn] at hiw
  have hAt' : AtW x.a.A (s.regs.rsi.toBitVec + -BitVec.ofNat 64 i * 8#64 - 8#64) (top - 1 - i) 0 := by
    have e : s.regs.rsi.toBitVec + -BitVec.ofNat 64 i * 8#64 - 8#64 = s.regs.rsi.toBitVec - BitVec.ofNat 64 (8 * i + 8) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_neg, BitVec.toNat_ofNat]; lia
    rw [e]; exact hAt
  have hArd := hAt'.rd hP.rd (n := 8) (by decide)
  have Fi := fun (_ : Unit) => hiw
  clear hiw rsF asF
  obtain ⟨rpF, apF⟩ := hUs.pair F 8 2 rfl hidx
  xstep 2
  clear rpF apF
  rw [Fi ()]
  refine ConLecheX86.F2.Store.Given.wpS_rd (rdA (A := x.a.A) rfl hAt' (by xent) hJ) (fun rX => ?_)
  xstep 1
  clear rX
  rw [hX]
  cases hEi : E[i] with
  | hole j =>
    rw [hEi] at hVi
    obtain ⟨hj, rfl⟩ := hVi.hole_inv
    have hlo := holeW_lo j (by lia)
    obtain ⟨Y, hY⟩ : ∃ Y, holeW j = Y := ⟨_, rfl⟩
    rw [hY] at hlo ⊢
    xrun hk
    xcut (.no g x.a.w)
    · exact ⟨hP.same, hH.wait_iff, hM.trans (bind_val (head_hole hhd hvf (by rw [List.getElem?_eq_getElem hiE, hEi])))⟩
    · show _ ⊨ MemF _ x R ra t g s.regs.rsp.toBitVec
      rw [← hMm, hMm']; exact hm
    · show 2 < 2 ^ 58 + ((n' + 1) * 2 ^ 33 + u); lia
  | clo t' V' o =>
    rw [hEi] at hVi
    obtain ⟨hl', hlb', top', hXe, htp, hV'⟩ := hVi.clo_inv
    have ht32 := hP.lt32 t' hl'
    have hlow := hXe ▸ cloW_lo (t := t') (top := top') (o := o) ht32 (by lia)
    have henv := hXe ▸ cloW_env (t := t') (top := top') (o := o) ht32 (by lia)
    clear hXe
    obtain ⟨T, hT⟩ : ∃ T, BitVec.setWidth 64 (BitVec.setWidth 32 X) = T := ⟨_, rfl⟩
    have hTn : T.toNat = t' := by rw [← hT, BitVec.toNat_setWidth, hlow]; lia
    obtain ⟨vt, hvt⟩ := Option.isSome_iff_exists.1 hl'
    have hst := viewE_span hok hvt
    simp only [Handle] at hst
    have ht0 : t' ≠ 0 := live_ne0 hok hl'
    have hixT : T.toNat < g.xi.img.us.length := by lia
    have hn' : 1 ≤ n' := by lia
    have hEi' : E[i]? = some (.clo t' V' o) := by rw [List.getElem?_eq_getElem hiE, hEi]
    have ha' : s.regs.rbp.toBitVec + BitVec.setWidth 64 (BitVec.setWidth 32 (X >>> 32) &&& 2147483647#32) = x.a.A + BitVec.ofNat 64 (8 * top') := by
      rw [hP.rbp]; congr 1
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, henv, BitVec.toNat_ofNat]
    have hE' : EnvN x.a.M g.σ.store g.ws x.a.A (s.regs.rbp.toBitVec + BitVec.setWidth 64 (BitVec.setWidth 32 (X >>> 32) &&& 2147483647#32)) x.a.w.nx n' V' := by
      rcases hV' with ⟨rfl, -, -⟩ | hV'
      · exact .inl ⟨rfl, hn'⟩
      · exact .inr ⟨top', ha', by lia, by lia, hV'⟩
    have hT0 : BitVec.setWidth 32 T ≠ 0#32 := by
      intro h0
      have := congrArg BitVec.toNat h0
      rw [BitVec.toNat_setWidth, hTn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ht32] at this
      exact ht0 this
    xstep 1
    rw [hT]
    obtain ⟨rsT, asT⟩ := hUs.tag T hixT
    xrun hk
    ·
      rename_i hc
      obtain ⟨f', a', rfl⟩ := app_of5 (ReduceNat.tag8_eq (c := 5#8) hok.arena hvt (by rw [← hTn]; exact hc))
      xcut (.standsl g n' t' V')
      · exact ⟨hP.same, hH.regs, hTn, hl', hlb', ⟨f', a', hvt⟩, hE', hM.trans (bind_run (head_var_app hhd hvf hEi' hvt))⟩
      · show _ ⊨ MemF _ x R ra t g s.regs.rsp.toBitVec
        rw [← hMm, hMm']; exact hm
      · show 2 ^ 58 + (n' * 2 ^ 33 + t') < 2 ^ 58 + ((n' + 1) * 2 ^ 33 + u); lia
    ·
      rename_i hc
      obtain ⟨j, rfl⟩ := bvar_of1 (ReduceNat.tag8_eq (c := 1#8) hok.arena hvt (by rw [← hTn]; exact hc))
      xcut (.no g x.a.w)
      · exact ⟨hP.same, hH.wait_iff, hM.trans (bind_val (head_var_var hhd hvf hEi' hvt))⟩
      · show _ ⊨ MemF _ x R ra t g s.regs.rsp.toBitVec
        rw [← hMm, hMm']; exact hm
      · show 2 < 2 ^ 58 + ((n' + 1) * 2 ^ 33 + u); lia
    ·
      rename_i hc5 hc1
      have h5 := ReduceNat.tag8_ne (c := 5#8) hok.arena hvt (by rw [← hTn]; exact hc5)
      have h1 := ReduceNat.tag8_ne (c := 1#8) hok.arena hvt (by rw [← hTn]; exact hc1)
      xcut (.standsh g t')
      · exact ⟨hP.same, hH.regs, hTn, hl', hM.trans (bind_val (head_var hhd hvf hEi' hvt (ne_app h5) (ne_bvar h1)))⟩
      · show _ ⊨ MemF _ x R ra t g s.regs.rsp.toBitVec
        rw [← hMm, hMm']; exact hm
      · show 2 ^ 57 < 2 ^ 58 + ((n' + 1) * 2 ^ 33 + u); lia

set_option maxHeartbeats 4000000 in
theorem r_opens (hregs : x.a.regs lv x.σ t) (g : St (KView.withEnv W)) (i : Nat) :
    (cuts W np lv x R ra t).Region ((walkC (KView.withEnv W) walkM np lv).Outcome 0 x R ra t) (.opens g i) := by
  xenter hk
  obtain ⟨hP, hS, hσ, him, hbx, h12, h11, hax, hcx, hdi, hdx, h13, hws, hpl⟩ := hpre
  have hdf := hP.df
  have hlen := hP.len
  have hlv := hS.area.lv
  have hM16 := hS.area.row.2.2
  have hnx := hS.area.nx.2
  have hst := hS.area.steps.2
  have hms : maskSteps = 1024 := rfl
  have hf : 1792 ≤ frameAt lv := by unfold frameAt; lia
  obtain ⟨-, -, -, hlive, hlb, hmM, hEnv, -⟩ := hregs
  have hdx' : s.regs.rdx.toBitVec = BitVec.ofNat 64 (x.a.m - i) := BitVec.eq_of_toNat_eq (by rw [hdx, BitVec.toNat_ofNat]; lia)
  have hAt : AtW x.a.A (s.regs.r11.toBitVec + s.regs.rdx.toBitVec * 8#64 - 8#64) (frameAt lv + (x.a.m - 1 - i)) 0 := by
    have h := frame_at x.a.A hlv (i := x.a.m - 1 - i) (by lia)
    have e : s.regs.r11.toBitVec + s.regs.rdx.toBitVec * 8#64 - 8#64 = frameP x.a.A lv + BitVec.ofNat 64 (8 * (x.a.m - 1 - i)) := by
      rw [h11, hdx']
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; lia
    rw [e]; exact h
  have hwr := hAt.wr hP.wr (n := 8) (by decide)
  have hJ : frameAt lv + (x.a.m - 1 - i) < g.ws.length := by rw [hP.len]; exact hAt.lt
  have hsum : s.regs.rax.toBitVec + s.regs.rcx.toBitVec = holeW i := by rw [hax, hcx]; exact hole_sum i
  have hdbl : s.regs.rax.toBitVec + s.regs.rax.toBitVec = BitVec.ofNat 64 (2 ^ (32 + (i + 1))) := by rw [hax]; exact pow_dbl i
  have hnum : s.regs.rcx.toBitVec + s.regs.rdi.toBitVec = BitVec.ofNat 64 (2 ^ 63 + (i + 1) * 2 ^ 48) := by rw [hcx, hdi]; exact num_step i
  have h13' : (s.regs.r13.toBitVec + 1#64).toNat = i + 1 := by rw [BitVec.toNat_add, h13, BitVec.toNat_ofNat]; lia
  have hdx1 : (s.regs.rdx.toBitVec - 1#64).toNat = x.a.m - (i + 1) := by rw [BitVec.toNat_sub, hdx, BitVec.toNat_ofNat]; lia
  obtain ⟨g', hg'⟩ : ∃ g' : St (KView.withEnv W), g' = { g with ws := g.ws.set (frameAt lv + (x.a.m - 1 - i)) (holeW i) } := ⟨_, rfl⟩
  have hS' : WalkS x lv g' x.a.w := by rw [hg']; exact hS.set (by lia) (by lia) _
  have hP' : PreF (KView.withEnv W) np lv x t g' s := by rw [hg']; exact hP.store (List.length_set ..)
  have hws' : ∀ j, j < i + 1 → g'.ws.getD (frameAt lv + (x.a.m - 1 - j)) 0#64 = holeW j := by
    intro j hj
    rw [hg']
    by_cases e : j = i
    · subst e; exact getD_set_self _ hJ
    · exact (getD_set_ne _ (by lia)).trans (hws j (by lia))
  have hpl' : g'.ws.getD (frameAt lv + 31) 0#64 = BitVec.ofNat 64 x.a.m := by rw [hg']; exact (getD_set_ne _ (by lia)).trans hpl
  have hσ' : g'.σ = x.σ := by rw [hg']; exact hσ
  have hwsg : g'.ws = g.ws.set (frameAt lv + (x.a.m - 1 - i)) (holeW i) := by rw [hg']
  have hxi : g'.xi = g.xi ∧ g'.φ = g.φ := by rw [hg']; exact ⟨rfl, rfl⟩
  clear hax hcx hdx' hpl
  simp only [Cut.mem, MemF]
  xstep 2
  rw [hsum]
  xrun hk
  ·
    rename_i hne
    have hne' : x.a.m - i ≠ 1 := by
      intro e
      rw [BitVec.eq_of_toNat_eq (hdx.trans (e.trans rfl : x.a.m - i = (1#64).toNat)), beq_self_eq_true] at hne
      exact Bool.noConfusion hne
    xcut (.opens g' (i + 1))
    · exact ⟨hP'.same, hS', hσ', by lia, hbx, h12, h11, hdbl, (BitVec.add_comm ..).trans hnum, hdi, hdx1, h13', hws', hpl'⟩
    · simp only [Cut.mem, MemF]; rw [hxi.1, hxi.2, hwsg]; xsep hm
    · show 2 ^ 59 + (x.a.m - (i + 1)) < 2 ^ 59 + (x.a.m - i); lia
  ·
    rename_i he
    have he' : x.a.m - i = 1 := by rw [← hdx, he]; rfl
    have hmi : x.a.m = i + 1 := by lia
    have hnew : placeR (g'.ws.getD (frameAt lv + 31) 0#64) .new := by
      rw [hpl']
      have h : (BitVec.ofNat 64 x.a.m).toNat = x.a.m := by rw [BitVec.toNat_ofNat]; lia
      constructor <;> (intro e; have e' := congrArg BitVec.toNat e; rw [h] at e'; simp at e'; lia)
    have hargs : ARep x.a.M g'.σ.store g'.ws (frameAt lv) (5 + x.a.w.nx) (maskHoles x.a.m) := by
      refine ⟨by rw [holes_length]; lia, fun j hj => ?_⟩
      have hj' : j < x.a.m := by rwa [holes_length] at hj
      rw [holes_length, hws' j (by lia), holes_get hj]
      exact .hole (by lia)
    have hEv : EnvR x.a.M g'.σ.store g'.ws x.a.A s.regs.r12.toBitVec x.a.w.nx x.a.V := by
      rw [hσ', h12]
      exact hEnv.keep (LKeep.refl _) (Nat.le_refl _) fun j h1 h2 => hS'.kept.2.2.1 j h1 h2
    xcut (.disp g' x.a.w x.a.t x.a.V (maskHoles x.a.m) .new)
    · refine ⟨hP'.same, ⟨⟨hS', by rw [holes_length]; exact h13'.trans hmi.symm, hargs, hnew⟩, hbx, by rw [hσ']; exact hlive, by rw [hσ']; exact hlb, hEv⟩, ?_⟩
      show walkM lv x.fe x.a x.σ = _
      unfold walkM
      rw [ite_eq_right (by lia), hσ']
    · simp only [Cut.mem, MemF]; rw [hxi.1, hxi.2, hwsg]; xsep hm
    · show x.a.w.steps * 2 ^ 40 + 2 ^ 20 < 2 ^ 59 + (x.a.m - i); lia

omit hk in
/-- The memory before the frame, with the frame's three words apart. -/
theorem mem0_split {b : BitVec 64} (hb : x.lo.toNat + 24 ≤ b.toNat) : Mem0 (KView.withEnv W) x R ra b =
    (b ↦₆₄ ra.toBitVec) ∗ memRegion (b - 8#64) 8 ∗ memRegion (b - 16#64) 8 ∗ memRegion (b - 24#64) 8 ∗
      (((X86WP.Heap.pointsToWords32 x.B x.x.img.us ∗ Binders.KRest (KView.withEnv W) x.S x.B x.x) ∗ KnotWords x.S x.lim x.φ x.e ∗ (x.a.A ↦₆₄* x.a.ws) ∗
        memRegion x.lo ((b - 24#64).toNat - x.lo.toNat)) ∗ R) := by
  have e8 : (b - 8#64).toNat = b.toNat - 8 := by rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have e16 : (b - 16#64).toNat = b.toNat - 16 := by rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have e24 : (b - 24#64).toNat = b.toNat - 24 := by rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [Mem0, ConLecheX86.F2.Prove.F7.Binders.kc_split, memRegion_split_below (n := 8) (by lia), show b - BitVec.ofNat 64 8 = b - 8#64 from rfl,
    show b.toNat - 8 = (b - 8#64).toNat from e8.symm,
    memRegion_split_below (n := 8) (by lia), show b - 8#64 - BitVec.ofNat 64 8 = b - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show (b - 8#64).toNat - 8 = (b - 16#64).toNat by lia,
    memRegion_split_below (n := 8) (by lia), show b - 16#64 - BitVec.ofNat 64 8 = b - 24#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show (b - 16#64).toNat - 8 = (b - 24#64).toNat by lia]
  ac_rfl

set_option maxHeartbeats 4000000 in
/-- **The entry**: the frame, the head and its environment, the place; `m` open arguments, or a question place. -/
theorem r_entry : (cuts W np lv x R ra t).Region ((walkC (KView.withEnv W) walkM np lv).Outcome 0 x R ra t) .entry := by
  xenter hk
  have hp := hpre
  obtain ⟨hrsp, hsv, hdf, hkept, hal, h14, h15, hregs, hrsi, hrep, hfu, hlim, hneed, hacc, hrd, hwr, harea⟩ := hpre
  obtain ⟨hdi, hdx, hbp, hlive, hlb, hmM, hEnv, hA⟩ := hregs
  have hok := hrep.1
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hlive
  have hsf := viewE_span hok hv
  simp only [Handle] at hsf
  have hcap32 : x.x.img.us.length ≤ 2 ^ 32 := by rw [hok.arena.len]; exact hok.wf2.cap_le
  have hB : RdOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := by rw [h15]; exact hacc.1.2.1
  have hix : s.regs.rdi.toBitVec.toNat < x.x.img.us.length := by lia
  have hn24 : x.lo.toNat + 24 ≤ s.regs.rsp.toBitVec.toNat := by unfold walkNeed at hneed; lia
  have hsl : cStackSlack = 331776 := rfl
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 24) (by lia)
  have hlen : x.a.ws.length = 2048 := hA.len
  have h4 : AtW x.a.A (s.regs.rbp.toBitVec + 32#64) 4 0 := ⟨by rw [hbp], by decide, by decide⟩
  have h31 : AtW x.a.A (x.a.ws.getD 4 0#64 + 248#64) (frameAt lv + 31) 0 := by rw [hA.frame]; exact frame_at _ hA.lv (i := 31) (by decide)
  have hr4 := h4.rd hrd (n := 8) (by decide)
  have hw31 := h31.wr hwr (n := 8) (by decide)
  have hJ : frameAt lv + 31 < x.a.ws.length := by rw [hlen]; exact h31.lt
  show wpS _ _ _ _ (Satisfies (Mem0 (KView.withEnv W) x R ra s.regs.rsp.toBitVec))
  rw [mem0_split W x R ra hn24, ← h15]
  obtain ⟨g1, hg1⟩ : ∃ g1 : St (KView.withEnv W), g1 = ⟨x.σ, x.x, x.φ, x.a.ws.set (frameAt lv + 31) s.regs.rdx.toBitVec⟩ := ⟨_, rfl⟩
  have hS1 : WalkS x lv g1 x.a.w := by
    have hS0 : WalkS x lv (⟨x.σ, x.x, x.φ, x.a.ws⟩ : St (KView.withEnv W)) x.a.w := ⟨hA, Nat.le_refl _, hlen, rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩
    rw [hg1]; exact hS0.set (by lia) (by lia) _
  have h31' : g1.ws.getD (frameAt lv + 31) 0#64 = s.regs.rdx.toBitVec := by rw [hg1]; exact getD_set_self _ hJ
  have hgσ : g1.σ = x.σ := by rw [hg1]
  have htn : t.regs.rsp.toBitVec.toNat = s.regs.rsp.toBitVec.toNat := by rw [hrsp]
  have hr24 : (s.regs.rsp.toBitVec - 24#64).toNat = s.regs.rsp.toBitVec.toNat - 24 := by rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  obtain ⟨hs3, hs5, hs12, hs13, hs14, hs15⟩ := hsv
  have hPF : ∀ s' : MachineData, s'.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 24#64 → s'.df = s.df → s'.regs.rbp = s.regs.rbp → s'.regs.r14 = s.regs.r14 →
      s'.regs.r15 = s.regs.r15 → PreF (KView.withEnv W) np lv x t g1 s' := by
    intro s' e1 e2 e3 e4 e5
    have hal' : (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0 := by lia
    have har' : StackArea x.lo (s.regs.rsp.toBitVec - 24#64 - 8#64) := by
      have h := harea.below (n := 32) (by unfold walkNeed at hneed; lia)
      rwa [show s.regs.rsp.toBitVec - BitVec.ofNat 64 32 = s.regs.rsp.toBitVec - 24#64 - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h
    rw [hg1]
    exact
      { rsp := by rw [e1, hr24, htn]; lia
        df := e2.trans hdf
        kept := ⟨rfl, rfl, rfl, rfl⟩
        bp := e3.trans hs5
        e14 := e4.trans hs14
        e15 := e5.trans hs15
        r14 := by rw [e4]; exact h14
        r15 := by rw [e5]; exact h15
        rbp := by rw [e3]; exact hbp
        al := by rw [e1]; exact hal'
        area := by rw [e1]; exact har'
        frd := by rw [e1]; exact hsr
        fwr := by rw [e1]; exact hsw
        lim := hlim
        need := by rw [e1, hr24]; lia
        fuel := hfu
        fuelx := Nat.le_refl _
        rep := hrep
        acc := hacc
        geom := KGeom.refl _
        ext := Store.Ext.refl _
        pads := KPadsKept.refl _ _
        rd := hrd
        wr := hwr
        len := (List.length_set ..).trans hlen }
  have hmf : ∀ mm : DataMem, mm ⊨ ((x.a.A ↦₆₄* x.a.ws.set (frameAt lv + 31) s.regs.rdx.toBitVec) ∗ ((s.regs.rsp.toBitVec - 24#64) ↦₆₄ s.regs.r13.toBitVec) ∗
      ((s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.r12.toBitVec) ∗ ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rbx.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      ((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.x.img.us ∗ Binders.KRest (KView.withEnv W) x.S s.regs.r15.toBitVec x.x) ∗ KnotWords x.S x.lim x.φ x.e ∗
        memRegion x.lo ((s.regs.rsp.toBitVec - 24#64).toNat - x.lo.toNat)) ∗ R) → mm ⊨ MemF (KView.withEnv W) x R ra t g1 (s.regs.rsp.toBitVec - 24#64) := by
    intro mm hm
    rw [hg1, memF_split, show s.regs.rsp.toBitVec - 24#64 + 24#64 = s.regs.rsp.toBitVec by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
      show s.regs.rsp.toBitVec - 24#64 + 16#64 = s.regs.rsp.toBitVec - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show s.regs.rsp.toBitVec - 24#64 + 8#64 = s.regs.rsp.toBitVec - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
      ← hs3, ← hs12, ← hs13, ← h15]
    xsep hm
  have hbx : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat = x.a.t := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hdi]; lia
  have hEv : EnvR x.a.M g1.σ.store g1.ws x.a.A s.regs.rsi.toBitVec x.a.w.nx x.a.V := by
    rw [hg1]; exact hEnv.set hA.nx.2 (by unfold frameAt; lia) _
  xstep 7
  refine ConLecheX86.F2.Store.Given.wpS_rd (rdA (A := x.a.A) rfl h4 (by xent) (by lia)) (fun rw4 => ?_)
  xstep 1
  clear rw4
  refine ConLecheX86.F2.Store.Given.wpS_wr (wrA (A := x.a.A) (v := s.regs.rdx.toBitVec) rfl h31 (by xent) hJ) (fun ww31 => ?_)
  xstep 1
  refine ConLecheX86.F2.Store.Given.wpS_units (B := s.regs.r15.toBitVec) (us := x.x.img.us) (by xent) hB (fun hUs => ?_)
  obtain ⟨rsd, asd⟩ := hUs.tag s.regs.rdi.toBitVec hix
  xrun hk
  ·
    rename_i hne _ _ _ _
    have hm0 : x.a.m ≠ 0 := by
      intro e
      rw [BitVec.eq_of_toNat_eq (hdx.trans (e.trans rfl : x.a.m = (0#64).toNat)), beq_self_eq_true] at hne
      exact Bool.noConfusion hne
    xcut (.opens g1 0)
    · exact ⟨hPF _ rfl rfl rfl rfl rfl, hS1, hgσ, by lia, hbx, hrsi, hA.frame, rfl, rfl, rfl, hdx, rfl, fun j hj => absurd hj (Nat.not_lt_zero _),
        h31'.trans (BitVec.eq_of_toNat_eq (by rw [hdx, BitVec.toNat_ofNat]; have := hA.row.2.2; lia))⟩
    · exact hmf _ hm
    · show 2 ^ 59 + (x.a.m - 0) < 2 ^ 60
      have := hA.row.2.2; lia
  ·
    rename_i h0 hc
    have hm0 : x.a.m = 0 := by rw [← hdx, h0]; rfl
    have h5 := ReduceNat.tag8_ne (c := 5#8) hok.arena hv (by rw [← hdi]; exact hc)
    xcut (.no g1 x.a.w)
    · refine ⟨hPF _ rfl rfl rfl rfl rfl, hS1.wait_iff, ?_⟩
      show walkM lv x.fe x.a x.σ = _
      unfold walkM
      rw [ite_eq_left hm0, hgσ]; exact place_other hv (ne_app h5)
    · exact hmf _ hm
    · show 2 < 2 ^ 60; lia
  ·
    rename_i h0 hc
    have hm0 : x.a.m = 0 := by rw [← hdx, h0]; rfl
    obtain ⟨f, a, rfl⟩ := app_of5 (ReduceNat.tag8_eq (c := 5#8) hok.arena hv (by rw [← hdi]; exact hc))
    have hcap : maskEnvCap = 1787 := rfl
    have hnx := hA.nx.2
    have hEn : EnvN x.a.M g1.σ.store g1.ws x.a.A s.regs.rsi.toBitVec x.a.w.nx (maskEnvCap + 2) x.a.V := by
      rcases hEv with h | ⟨top, ha, htp, h⟩
      · exact .inl ⟨h, by lia⟩
      · exact .inr ⟨top, ha, htp, by lia, h⟩
    xcut (.standsl g1 (maskEnvCap + 2) x.a.t x.a.V)
    · refine ⟨hPF _ rfl rfl rfl rfl rfl, ⟨⟨hS1, rfl, ⟨Nat.zero_le _, fun j hj => absurd hj (Nat.not_lt_zero _)⟩, h31'.trans h0⟩, hbx, by rw [hgσ]; exact hlive,
        by rw [hgσ]; exact hlb, hEv⟩, hdi, by rw [hgσ]; exact hlive, by rw [hgσ]; exact hlb, ⟨f, a, by rw [hgσ]; exact hv⟩, hEn, ?_⟩
      show walkM lv x.fe x.a x.σ = _
      unfold walkM
      rw [ite_eq_left hm0, hgσ]; exact place_app hv
    · exact hmf _ hm
    · have hts : s.regs.rdi.toBitVec.toNat < 2 ^ 32 := by lia
      show 2 ^ 58 + ((maskEnvCap + 2) * 2 ^ 33 + x.a.t) < 2 ^ 60
      rw [← hdi, hcap]; lia

end

end ConLecheX86.F2.Prove.F7.Mask
