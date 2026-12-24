import ConLecheX86.F2.Prove.F7.Mask.WalkStuck
import ConLecheX86.F2.Prove.F7.ProjPair
import ConLecheX86.F2.Prove.F7.PairMeets2
import ConLecheX86.Prove.F7.Pw164R6
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Walk.GoModel
import ConLecheX86.F2.Prove.Head.RegConstVal
import ConLecheX86.F2.Store.GivenUnits

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Link ConLecheX86.Link.Head
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F7.Mask.Pf
open_if_ns ConLecheX86.Prove
open ConLecheX86.F2.Prove.F7.Mask

/-! ## The model -/

section Model

variable {V : KView} {x : KArgs V WA} {lv : Nat} {g : St V} {w : MW} {h v : Handle} {L : List MV}

/-- A value that is no projection function: the kept value. -/
theorem to_value (hS : StepIs x lv g w (projFnH v >>= abbrW x.fe h L w)) (hp : projFnH v g.σ = .ok (none, g.σ)) : StepIs x lv g w (valueW h L w) :=
  Eq.trans hS (bind_run (bind_val hp))

/-- The structure's argument does not stand, or no argument stands behind it, or it is an open one: refused. -/
theorem pf_no {m i : Nat} {sn : Handle} (hS : StepIs x lv g w (projFnH v >>= abbrW x.fe h L w)) (hp : projFnH v g.σ = .ok (some (m + 1, sn, i), g.σ))
    (hn : L.length ≤ m + 1 ∨ (∃ j, L[m]? = some (.hole j)) ∨ ∃ t V o, L[m]? = some (.clo t V o) ∧ g.σ.store.lbr t ≠ 0) : EndIs x lv g false w := by
  suffices hX : (projFnH v >>= abbrW x.fe h L w) g.σ = Except.ok (MNext.ret false w, g.σ) from Eq.trans hS (bind_val hX)
  rw [bind_val hp]
  unfold abbrW
  dsimp only
  cases hm : L[m]? with
  | none => rfl
  | some a =>
    cases a with
    | hole j => rfl
    | clo t V o =>
      dsimp only
      have hlt : m < L.length := (List.getElem?_eq_some_iff.1 hm).1
      by_cases h1 : m + 1 = L.length
      · rw [ite_eq_left h1]; rfl
      · rw [ite_eq_right h1]
        rcases hn with h2 | ⟨j, h2⟩ | ⟨t', V', o', h2, h3⟩
        · exact absurd (Nat.le_antisymm hlt h2) h1
        · rw [hm] at h2; cases h2
        · rw [hm] at h2; cases h2
          rw [bind_val (run_lbr t), ite_eq_right h3]; rfl

/-- The structure is a closed node and an argument stands behind it: the projection's node is made and asked. -/
theorem pf_yes {m i : Nat} {sn t : Handle} {E : List MV} {o : Bool} (hS : StepIs x lv g w (projFnH v >>= abbrW x.fe h L w))
    (hp : projFnH v g.σ = .ok (some (m + 1, sn, i), g.σ)) (hL : m + 1 < L.length) (hm : L[m]? = some (.clo t E o)) (h0 : g.σ.store.lbr t = 0) :
    StepIs x lv g w (mkProjHF2 sn i t >>= fun u => maskFieldF2 x.fe u (L.drop (m + 1)) .loop w) := by
  refine Eq.trans hS (bind_run ?_)
  rw [bind_val hp]
  unfold abbrW
  dsimp only
  rw [hm]
  dsimp only
  rw [ite_eq_right (Nat.ne_of_lt hL), bind_val (run_lbr t), ite_eq_left h0]

theorem made {σ σ' : RState} {sn i f u : Nat} (hwf : σ.store.WF2) (hn : (σ.store.decodeN sn).isSome) (hl : LiveE σ.store f)
    (hm : mkProjHF2 sn i f σ = .ok (u, σ')) : σ'.store.WF2 ∧ σ'.store.viewE? u = some (.proj sn i f) := by
  have hm' : ConLecheX86.Model.mkEF2 (.proj sn i f) σ = .ok (u, σ') := hm
  obtain ⟨st', hi, rfl⟩ := ConLecheX86.Link.liftW_ok.mp hm'
  obtain ⟨e, hv⟩ := Option.isSome_iff_exists.1 hl
  have hk : σ.store.KidsOK (.e (.proj sn i f)) := by
    simp only [Store.KidsOK]; exact ⟨hn, ConLecheX86.Link.decodeE_isSome_of_view hwf.toWF hv⟩
  obtain ⟨h1, -, hn, -⟩ := Store.internC2_spec_WF2 hwf hk hi
  exact ⟨h1, ConLecheX86.Link.viewE_of_node hn⟩

/-- The stored range of a live node, as `cmpw $0, 2(..)` reads it. -/
theorem rng {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Handle} (hl : LiveE st h) :
    BitVec.setWidth 16 (img.us.getD h 0#32 >>> 16) = 0#16 ↔ st.lbr h = 0 := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hl
  exact ⟨Head.cvRng_zero hok hv, Head.cvRng hok hv⟩

/-- The arguments behind the first `n`. -/
theorem args_drop {M b p : Nat} {st : Store} {ws : List (BitVec 64)} (h : ARep M st ws b p L) (n : Nat) (hn : n ≤ L.length) : ARep M st ws b p (L.drop n) := by
  refine ⟨by rw [List.length_drop]; have := h.1; omega, fun i hi => ?_⟩
  rw [List.length_drop] at hi ⊢
  have h2 := h.2 (n + i) (by omega)
  rw [show L.length - 1 - (n + i) = L.length - n - 1 - i by omega] at h2
  rw [List.getElem_drop]; exact h2

/-- `(%r11,%r13,8)`: the argument's word. -/
theorem arg_at0 (A : BitVec 64) {j : Nat} {r11 r13 : BitVec 64} (hl : lv ≤ maskLevels) (h11 : r11 = frameP A lv) (hcx : r13.toNat = j) (hj : j ≤ 31) :
    AtW A (r11 + r13 * 8#64) (frameAt lv + j) 0 := by
  have hc : maskLevels = 7 := rfl
  refine ⟨?_, by unfold frameAt; omega, by decide⟩
  subst h11
  have hr : r13 = BitVec.ofNat 64 j := BitVec.eq_of_toNat_eq (by rw [hcx, BitVec.toNat_ofNat]; omega)
  subst hr
  unfold frameP
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

/-- A lambda's body: the unit that holds it, and what is known of it. -/
theorem lam_units {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h ty bd : Nat} (hv : st.viewE? h = some (.lam ty bd)) :
    img.us.getD (h + 2) 0#32 = BitVec.ofNat 32 bd ∧ bd < 2 ^ 32 ∧ bd < h ∧ h + 2 < img.us.length ∧ LiveE st bd := by
  obtain ⟨-, hF, -, hsp, h32⟩ := live_facts2 hok hv
  obtain ⟨-, hlt, -, hlb⟩ := ConLecheX86.Prove.F7.Pw164.lam_kids hok.wf hv
  have hu : (Node.e (NodeE.lam ty bd)).units = 3 := rfl
  exact ⟨hF.2, by omega, hlt, by omega, hlb⟩

/-- A variable's number, as the word that holds it. -/
theorem bvar_word {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h j : Nat} (hv : st.viewE? h = some (.bvar j)) :
    u64At img.us (h + 2) = BitVec.ofNat 64 j ∧ j < 2 ^ 64 ∧ h + 3 < img.us.length := by
  obtain ⟨-, hF, -, hsp, -⟩ := live_facts2 hok hv
  obtain ⟨ent, he, hn⟩ := node?_eq_some (ConLecheX86.Prove.F5.Spine.node_of_viewE hv)
  have hfit := hok.wf.fits h ent he
  rw [hn] at hfit
  have hu : (Node.e (NodeE.bvar j)).units = 6 := by simp [Node.units, Node.small, Node.words]
  have hj : j < 65536 := by simpa [Node.fits] using hfit
  exact ⟨hF, by omega, by omega⟩

section Value

variable {fuel n v : Nat} {σ : RState}

/-! The value of the abbreviation, one node of it. -/

theorem peel_lam {ty bd : Handle} (hv : σ.store.viewE? v = some (.lam ty bd)) : projFnGo (fuel + 1) n v σ = projFnGo fuel (n + 1) bd σ := by
  rw [projFnGo, bind_val (run_view hv)]

theorem peel_proj {sn i e : Nat} (hv : σ.store.viewE? v = some (.proj sn i e)) (he : σ.store.viewE? e = some (.bvar 0)) :
    projFnGo (fuel + 1) n v σ = .ok (some (n, sn, i), σ) := by
  rw [projFnGo, bind_val (run_view hv)]
  dsimp only
  rw [bind_val (run_view he)]
  rfl

theorem peel_proj_no {sn i e : Nat} {w : NodeE} (hv : σ.store.viewE? v = some (.proj sn i e)) (he : σ.store.viewE? e = some w) (hw : w ≠ .bvar 0) :
    projFnGo (fuel + 1) n v σ = .ok (none, σ) := by
  rw [projFnGo, bind_val (run_view hv)]
  dsimp only
  rw [bind_val (run_view he)]
  cases w with
  | bvar j =>
    cases j with
    | zero => exact absurd rfl hw
    | succ j => rfl
  | _ => rfl

theorem peel_other {w : NodeE} (hv : σ.store.viewE? v = some w) (h6 : tagOf (.e w) ≠ 6) (h11 : tagOf (.e w) ≠ 11) :
    projFnGo (fuel + 1) n v σ = .ok (none, σ) := by
  rw [projFnGo, bind_val (run_view hv)]
  cases w with
  | lam _ _ => exact absurd rfl h6
  | proj _ _ _ => exact absurd rfl h11
  | _ => rfl

end Value

end Model

section Region

variable [XHost] (W : KView) {k : Nat} (hk : XInfixAt code k) (np lv : Nat) (x : KArgs (KView.withEnv W) WA) (R : SepProp) (ra : Int64) (t : MachineData)

attribute [local xside] rdA rdAhi rdAlo wrA

set_option maxHeartbeats 4000000 in
include hk in
theorem r_peel {nm : Nat} (hnm : nm ≤ np) (hmp : (mkProjK (KView.withEnv W) nm).Meets 0 (Kraken.Labels.label! "st_mk_proj")) (g : St (KView.withEnv W)) (w : MW) (h : Handle)
    (L : List MV) (c us v : Handle) (l u : Nat) :
    (cuts W np lv x R ra t).Region ((walkC (KView.withEnv W) walkM np lv).Outcome 0 x R ra t) (.peel g w h L c us v l u) := by
  xenter hk
  obtain ⟨hF, hH, hv, h11, hcx, hdx, ⟨ty, bd, hu⟩, hum, ⟨fuel, hfu, hpf⟩, hS⟩ := hpre
  have hok := hF.rep.1
  have hcap : g.xi.img.us.length ≤ 2 ^ 32 := by rw [hok.arena.len]; exact hok.wf2.cap_le
  have hU := hF.units
  obtain ⟨hu2, hb32, hlt, hsf, hlb⟩ := lam_units hok hu
  obtain ⟨vb, hvb⟩ := Option.isSome_iff_exists.mp hlb
  have hvb8 := viewE_span hok hvb
  simp only [Handle] at hvb8
  have hix : s.regs.rcx.toBitVec.toNat + 2 < g.xi.img.us.length := by rw [hcx]; exact hsf
  have hcx' : (BitVec.setWidth 64 (g.xi.img.us.getD (s.regs.rcx.toBitVec.toNat + 2) 0#32)).toNat = bd := by
    rw [hcx, hu2]; exact ConLecheX86.F2.Prove.F5.Spine.unit_zext hb32
  have hix' : (BitVec.setWidth 64 (g.xi.img.us.getD (s.regs.rcx.toBitVec.toNat + 2) 0#32)).toNat < g.xi.img.us.length := by rw [hcx']; omega
  have hdx' : (s.regs.rdx.toBitVec + 1#64).toNat = l + 1 := by
    rw [BitVec.toNat_add, hdx, BitVec.toNat_ofNat]; omega
  obtain ⟨fuel', rfl⟩ : ∃ f', fuel = f' + 1 := ⟨fuel - 1, by omega⟩
  have hpf' : projFnH v g.σ = projFnGo fuel' (l + 1) bd g.σ := hpf.trans (peel_lam hu)
  have hdf := hF.df
  have hkept := hF.kept
  clear hu2
  simp only [Cut.mem]
  rw [memF_split, ← hF.r15]
  refine ConLecheX86.F2.Store.Given.wpS_units (B := s.regs.r15.toBitVec) (us := g.xi.img.us) (by xent) hU (fun hUp => ?_)
  obtain ⟨rp2, ap2⟩ := hUp.unit s.regs.rcx.toBitVec 8 2 rfl hix
  obtain ⟨rpt, apt⟩ := hUp.tag (BitVec.setWidth 64 (g.xi.img.us.getD (s.regs.rcx.toBitVec.toNat + 2) 0#32)) hix'
  xstep 4
  clear rp2 ap2 rpt apt
  xstep 1
  ·
    rename_i hb
    rw [hcx'] at hb
    have h6 := ReduceNat.tag8_eq hok.arena hvb hb
    obtain ⟨ty', bd', rfl⟩ := ConLecheX86.Prove.F7.WhnfCore.lam_of_tag h6
    xcut (.peel g w h L c us v (l + 1) bd)
    · exact ⟨hF.same, hH.regs, hv, h11, hcx', hdx', ⟨ty', bd', hvb⟩, by omega, ⟨fuel', by omega, hpf'⟩, hS⟩
    · show m ⊨ MemF (KView.withEnv W) x R ra t g s.regs.rsp.toBitVec
      rw [memF_split, ← hF.r15]; exact hm
    · show _ * _ + (_ + _) < _ * _ + (_ + _)
      omega
  rename_i hb
  rw [hcx'] at hb
  have h6 := ReduceNat.tag8_ne hok.arena hvb hb
  clear hb
  have hval : ∀ {s' : MachineData}, projFnGo fuel' (l + 1) bd g.σ = .ok (none, g.σ) → PreF (KView.withEnv W) np lv x t g s' → BareS x lv g w h L .loop s' →
      Cut.pre W np lv x t (.value g w h L c us) s' := fun hn h1 h2 => ⟨h1, h2, hv, to_value hS (hpf'.trans hn)⟩
  have hval9 : (Cut.value g w h L c us).meas x < (Cut.peel g w h L c us v l u).meas x := by
    show _ * _ + _ < _ * _ + (_ + _)
    omega
  obtain ⟨fuel2, rfl⟩ : ∃ f', fuel' = f' + 1 := ⟨fuel' - 1, by omega⟩
  xstep 2
  ·
    rename_i hb
    rw [hcx'] at hb
    have h11' := ReduceNat.tag8_ne hok.arena hvb hb
    xcut (.value g w h L c us)
    · exact hval (peel_other hvb h6 h11') hF.same hH.regs
    · show m ⊨ MemF (KView.withEnv W) x R ra t g s.regs.rsp.toBitVec
      rw [memF_split, ← hF.r15]; exact hm
    · exact hval9
  rename_i hb
  rw [hcx'] at hb
  have h11' := ReduceNat.tag8_eq hok.arena hvb hb
  clear hb h6
  obtain ⟨sn, i, e, rfl⟩ := ProjPair.proj_of_tag h11'
  obtain ⟨hp2, hp3, hp6, hp8⟩ := ProjPair.Pair.proj_units hok hvb
  obtain ⟨hsnl, hev, hle, hi64, -, hsnd⟩ := ProjPair.proj_facts hok hvb
  obtain ⟨we, hwe⟩ := Option.isSome_iff_exists.mp hle
  have hse := viewE_span hok hwe
  have he32 : e < 2 ^ 32 := hle.lt32 hok.wf
  simp only [Handle] at hse he32
  have hix3 : (BitVec.setWidth 64 (g.xi.img.us.getD (s.regs.rcx.toBitVec.toNat + 2) 0#32)).toNat + 3 < g.xi.img.us.length := by rw [hcx']; omega
  have hex : (BitVec.setWidth 64 (g.xi.img.us.getD (bd + 3) 0#32)).toNat = e := by
    rw [hp3]; exact ConLecheX86.F2.Prove.F5.Spine.unit_zext he32
  have hixe : (BitVec.setWidth 64 (g.xi.img.us.getD (bd + 3) 0#32)).toNat < g.xi.img.us.length := by rw [hex]; omega
  clear hp3
  xstep 1
  rw [hcx']
  obtain ⟨rpe, ape⟩ := hUp.tag (BitVec.setWidth 64 (g.xi.img.us.getD (bd + 3) 0#32)) hixe
  by_cases h1 : tagOf (.e we) = 1
  case neg =>
    have hnb : we ≠ .bvar 0 := by rintro rfl; exact h1 rfl
    xstep 2
    · xcut (.value g w h L c us)
      · exact hval (peel_proj_no hvb hwe hnb) hF.same hH.regs
      · show m ⊨ MemF (KView.withEnv W) x R ra t g s.regs.rsp.toBitVec
        rw [memF_split, ← hF.r15]; exact hm
      · exact hval9
    · rename_i hb1
      rw [hex] at hb1
      exact absurd (ReduceNat.tag8_eq hok.arena hwe hb1) h1
  obtain ⟨j, rfl⟩ : ∃ j, we = .bvar j := by cases we <;> simp [tagOf] at h1 <;> exact ⟨_, rfl⟩
  obtain ⟨hw2, hj64, hje⟩ := bvar_word hok hwe
  have hixe3 : (BitVec.setWidth 64 (g.xi.img.us.getD (bd + 3) 0#32)).toNat + 3 < g.xi.img.us.length := by rw [hex]; omega
  have hW2 := fun (_ : Unit) => hw2
  clear h1 hw2
  xstep 2
  · rename_i hb1
    rw [hex] at hb1
    exact absurd rfl (ReduceNat.tag8_ne hok.arena hwe hb1)
  clear rpe ape
  obtain ⟨rpj, apj⟩ := hUp.pair (BitVec.setWidth 64 (g.xi.img.us.getD (bd + 3) 0#32)) 8 2 rfl (by omega)
  xstep 2
  clear rpj apj
  ·
    rename_i hj
    rw [hex, hW2 ()] at hj
    have hj0 : j ≠ 0 := by rintro rfl; exact absurd hj (by decide)
    xcut (.value g w h L c us)
    · refine hval (peel_proj_no hvb hwe ?_) hF.same hH.regs
      intro h; cases h; exact hj0 rfl
    · show m ⊨ MemF (KView.withEnv W) x R ra t g s.regs.rsp.toBitVec
      rw [memF_split, ← hF.r15]; exact hm
    · exact hval9
  rename_i hj
  rw [hex, hW2 ()] at hj
  have hj0 : j = 0 := by
    have := congrArg BitVec.toNat hj
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
    omega
  subst hj0
  clear hj
  have hp := hpf'.trans (peel_proj hvb hwe)
  have h13 := hH.r13
  have h31 := hH.args.1
  have hbd2 : (BitVec.setWidth 64 (g.xi.img.us.getD (s.regs.rcx.toBitVec.toNat + 2) 0#32)).toNat + 2 < g.xi.img.us.length := by rw [hcx']; omega
  have hbd7 : (BitVec.setWidth 64 (g.xi.img.us.getD (s.regs.rcx.toBitVec.toNat + 2) 0#32)).toNat + 7 < g.xi.img.us.length := by rw [hcx']; omega
  have hD := fun (_ : Unit) => (⟨hp2, hp6⟩ : _ ∧ _)
  clear hp2 hp6
  have hno : ∀ {s' : MachineData}, PreF (KView.withEnv W) np lv x t g s' → EndIs x lv g false w → Cut.pre W np lv x t (.no g w) s' := fun h1 h2 => ⟨h1, hH.toWalkS.wait_no, h2⟩
  have hno9 : (Cut.no g w).meas x < (Cut.peel g w h L c us v l u).meas x := by
    show 2 < _ * _ + (_ + _)
    omega
  xrun hk
  ·
    rename_i hz
    have hle1 : L.length ≤ l + 1 := by
      rw [BitVec.ult_eq_decide, decide_eq_false_iff_not, hdx', h13] at hz; omega
    xcut (.no g w)
    · exact hno hF.same (pf_no hS hp (.inl hle1))
    · show m ⊨ MemF (KView.withEnv W) x R ra t g s.regs.rsp.toBitVec
      rw [memF_split, ← hF.r15]; exact hm
    · exact hno9
  rename_i hz
  have hL : l + 1 < L.length := by
    rw [BitVec.ult_eq_decide, decide_eq_true_eq, hdx', h13] at hz; exact hz
  clear hz
  have hj : (s.regs.r13.toBitVec - (s.regs.rdx.toBitVec + 1#64)).toNat = L.length - (l + 1) := by
    have h64 := (s.regs.r13.toBitVec).isLt
    rw [BitVec.toNat_sub, hdx', h13]; omega
  have hat := arg_at0 x.a.A hH.area.lv h11 hj (by omega)
  have hrd := hat.rd (n := 4) hF.rd (by decide)
  have hltw : frameAt lv + (L.length - (l + 1)) < g.ws.length := by rw [hF.len]; exact hat.lt
  have hav := hH.args.2 l (Nat.lt_of_succ_lt hL)
  rw [show L.length - 1 - l = L.length - (l + 1) by omega] at hav
  have hge : L[l]? = some (L[l]'(Nat.lt_of_succ_lt hL)) := List.getElem?_eq_getElem _
  have hc : maskEnvCap = 1787 := rfl
  have hnx := hH.area.nx.2
  have hlo := hav.lo hH.area.row.2.2 (by omega) hF.lt32
  generalize L[l]'(Nat.lt_of_succ_lt hL) = a at hav hge hlo
  cases a with
  | hole j =>
    refine ConLecheX86.F2.Store.Given.wpS_rd (rdAlo (A := x.a.A) rfl hat (by xent) hltw) (fun rpa => ?_)
    xstep 3
    · xcut (.no g w)
      · exact hno hF.same (pf_no hS hp (.inr (.inl ⟨j, hge⟩)))
      · show m ⊨ MemF (KView.withEnv W) x R ra t g s.regs.rsp.toBitVec
        rw [memF_split, ← hF.r15]; exact hm
      · exact hno9
    · rename_i hz
      have h0 : BitVec.setWidth 32 (g.ws.getD (frameAt lv + (L.length - (l + 1))) 0#64) = 0#32 := BitVec.eq_of_toNat_eq hlo
      rw [h0] at hz
      exact absurd hz (by decide)
  | clo a E o =>
    obtain ⟨hla, -, -⟩ := hav.clo_inv
    clear hav
    have ha32 : a < 2 ^ 32 := hF.lt32 _ hla
    obtain ⟨va, hva⟩ := Option.isSome_iff_exists.mp hla
    have hsa := viewE_span hok hva
    have ha0 := (ConLecheX86.F2.Prove.F5.HLB.live_facts2 hok hva).2.2.1
    simp only [Handle] at hsa ha32 ha0
    have hax : (BitVec.setWidth 64 (BitVec.setWidth 32 (g.ws.getD (frameAt lv + (L.length - (l + 1))) 0#64))).toNat = a := by
      rw [BitVec.toNat_setWidth, hlo]; exact Nat.mod_eq_of_lt (Nat.lt_trans ha32 (by decide))
    have hixa : (BitVec.setWidth 64 (BitVec.setWidth 32 (g.ws.getD (frameAt lv + (L.length - (l + 1))) 0#64))).toNat < g.xi.img.us.length := by rw [hax]; omega
    refine ConLecheX86.F2.Store.Given.wpS_rd (rdAlo (A := x.a.A) rfl hat (by xent) hltw) (fun rpa => ?_)
    obtain ⟨rph, aph⟩ := hUp.high (BitVec.setWidth 64 (BitVec.setWidth 32 (g.ws.getD (frameAt lv + (L.length - (l + 1))) 0#64))) hixa
    obtain ⟨rp8, ap8⟩ := hUp.unit (BitVec.setWidth 64 (g.xi.img.us.getD (s.regs.rcx.toBitVec.toNat + 2) 0#32)) 8 2 rfl (by rw [hcx']; omega)
    obtain ⟨rp6, ap6⟩ := hUp.pair (BitVec.setWidth 64 (g.xi.img.us.getD (s.regs.rcx.toBitVec.toNat + 2) 0#32)) 24 6 rfl (by rw [hcx']; omega)
    xrun hk
    ·
      rename_i hz
      have := congrArg BitVec.toNat hz
      rw [hlo] at this
      rw [show a = 0 from this] at ha0
      exact absurd ha0 (by decide)
    ·
      rename_i hz
      rw [hax] at hz
      have h0 : g.σ.store.lbr a ≠ 0 := fun h' => by rw [(rng hok hla).mpr h'] at hz; exact absurd hz (by decide)
      xcut (.no g w)
      · exact hno hF.same (pf_no hS hp (.inr (.inr ⟨a, E, o, hge, h0⟩)))
      · show m ⊨ MemF (KView.withEnv W) x R ra t g s.regs.rsp.toBitVec
        rw [memF_split, ← hF.r15]; exact hm
      · exact hno9
    ·
      rename_i hz
      rw [hax] at hz
      have h0 := (rng hok hla).mp hz
      clear hz
      have hS2 := pf_yes hS hp hL hge h0
      have hsn32 : sn < 2 ^ 32 := Nat.lt_trans hsnl hb32
      have hdi : (BitVec.setWidth 64 (g.xi.img.us.getD ((BitVec.setWidth 64 (g.xi.img.us.getD (s.regs.rcx.toBitVec.toNat + 2) 0#32)).toNat + 2) 0#32)).toNat = sn := by
        rw [hcx', (hD ()).1]; exact ConLecheX86.F2.Prove.F5.Spine.unit_zext hsn32
      have hsi : (u64At g.xi.img.us ((BitVec.setWidth 64 (g.xi.img.us.getD (s.regs.rcx.toBitVec.toNat + 2) 0#32)).toNat + 6)).toNat = i := by
        rw [hcx', (hD ()).2, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hi64
      xcallK hmp with (KArgs.next (KView.withEnv W) x g.xi g.σ g.φ (⟨sn, i, a⟩ : ConLecheX86.Prove.F7.HNH)) (frame := F1)
      case hmem => simp only [KAt]; rw [Binders.kc_split, ← hF.r15]; xent
      case h14 => exact hF.r14
      case h15 => exact hF.r15
      case hregs => exact ⟨hdi, hsi, hax, hsnd, hla⟩
      case hrep => exact hF.rep
      case hn => exact hF.fuel
      case htop => exact hF.fuel
      case hlo => exact hF.lim
      case hneed => exact hF.callee hnm
      case hacc => exact hF.kacc
      case hxacc => trivial
      case hdf => exact hF.df
      case harea => exact hF.area
      case hal => exact hF.al
      case hend =>
        intro ra' a' s' hg' hm'
        exact X86WP.Runs.done (Or.inl (out_end hg' hF.e14 hF.e15 hkept (MajorIsProof.end_any hm' (by xent))))
      case hret =>
        intro s1 u' σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hpk1
        obtain ⟨hr1, hl1⟩ := hres1
        obtain ⟨hwf1, hv1⟩ := made hok.wf2 hsnd hla hm1
        have hu0 : σ1.store.lbr u' = 0 := by
          rw [ConLecheX86.F2.Prove.Walk.lbr_proj hwf1.toWF hv1, (LKeep.of_ext hext1 _ hla).2]; exact h0
        have hF1 := hF.step hrep1 hgeo1 hext1 hφ1 hpk1 (s' := s)
        have hA1 := hH.toArgS.keep hext1 (xi' := x1) (φ' := φ1) (s' := s)
        simp only [KAt]
        xrun hk
        xcut (.ask { g with σ := σ1, xi := x1, φ := φ1 } w u' (L.drop (l + 1)) .loop)
        · refine ⟨hF1.same (hdf := hdf.symm), ⟨hA1.toWalkS, ?_, args_drop hA1.args _ (Nat.le_of_lt hL), hA1.place⟩, hr1, ⟨sn, i, a, hv1⟩, hu0,
            Eq.trans hS2 (bind_run (bind_val hm1))⟩
          rw [List.length_drop]; exact hj
        · show m ⊨ MemF _ x R ra t _ s.regs.rsp.toBitVec
          simp only [MemF]
          xsep hm
        · show _ * _ + _ < _ * _ + (_ + _)
          omega

end Region

end ConLecheX86.F2.Prove.F7.Mask.Pf
