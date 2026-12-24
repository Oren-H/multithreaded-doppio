import ConLecheX86.F2.Prove.Head.RProjOpenField
import ConLecheX86.F2.Prove.F7.ReduceProjHead
import ConLecheX86.F2.Prove.F7.ReduceProjWalk

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Link.Head
open ConLecheX86.Prove.F7 (KSig KnotWords cStackSlack fuelTop LiveE resH)
open ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.Env (kindOf c5Of tableAt u32At EnvImg CRecOK EnvCells EnvAcc)
open ConLecheX86.F2.Prove.Env (nw EnvRep)
open ConLecheX86.Prove.Env.TblWord ConLecheX86.F2.Prove.Env.TblWord

namespace ConLecheX86.F2.Prove.Head.POpen

variable [XHost] {L : Lim2} {W : KView} {hs : W.Stk} {K : EnvV → Nat → Bool → KnotH} {C : EnvV → Bool → KnotH → WmFns}
  {wm : WMem (KView.withEnv W)}
variable {n : Nat} {y : KArgs (KView.withEnv W) RunA} {R : SepProp} {ra : Int64} {t : MachineData} {b : BitVec 64}
  {M : Except Stop ((Handle × Bool) × RState)}

omit [XHost] in
theorem byte_is {w : BitVec 64} {c : Nat} (hc : c < 256) (h : BitVec.setWidth 8 w = BitVec.ofNat 8 c) : fld w 0 8 = c := by
  have h2 := congrArg BitVec.toNat h
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h2
  simp only [ConLecheX86.Prove.Store.fld, Nat.pow_zero, Nat.div_one]
  omega

omit [XHost] in
theorem byte_not {w : BitVec 64} {c : Nat} (hc : c < 256) (h : (BitVec.setWidth 8 w == BitVec.ofNat 8 c) = false) : fld w 0 8 ≠ c := by
  intro h0
  have h1 : BitVec.setWidth 8 w = BitVec.ofNat 8 c := by
    apply BitVec.eq_of_toNat_eq
    simp only [ConLecheX86.Prove.Store.fld, Nat.pow_zero, Nat.div_one] at h0
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  rw [h1] at h
  simp at h

omit [XHost] in
theorem hi_ofNat (w : BitVec 64) : BitVec.setWidth 64 (BitVec.setWidth 32 (w >>> 32)) = BitVec.ofNat 64 (fld w 32 32) := by
  apply BitVec.eq_of_toNat_eq
  rw [sw_hi, BitVec.toNat_ofNat]
  have : fld w 32 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  omega

omit [XHost] in
theorem idx_k {o k : Nat} (h : o < 2 ^ 32) (hk : k < 8) : (BitVec.ofNat 64 o * 8#64 + BitVec.ofNat 64 (8 * k)).toNat / 8 = o + k := by
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

omit [XHost] in
theorem low_eq {r : BitVec 64} {v : Nat} {w : BitVec 64} (hr : r.toNat = v) (hv : v < 2 ^ 32) : (BitVec.setWidth 32 r = BitVec.setWidth 32 w) ↔ fld w 0 32 = v := by
  subst hr
  constructor
  · intro h
    have h2 := congrArg BitVec.toNat h
    simp only [BitVec.toNat_setWidth] at h2
    simp only [ConLecheX86.Prove.Store.fld, Nat.pow_zero, Nat.div_one]
    omega
  · intro h
    apply BitVec.eq_of_toNat_eq
    simp only [ConLecheX86.Prove.Store.fld, Nat.pow_zero, Nat.div_one] at h
    simp only [BitVec.toNat_setWidth]
    omega

omit [XHost] in
theorem fld_hi_lt (w : BitVec 64) : fld w 32 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)

/-- The cells the tests read: the arena, the environment's base and its words; the others are one. -/
theorem mem_split (y : KArgs (KView.withEnv W) RunA) (R : SepProp) (ra : Int64) (t : MachineData) (b : BitVec 64) (g' : G W) :
    ∃ Rest : SepProp, Mem y R ra t b g' = X86WP.Heap.pointsToWords32 y.B g'.x.img.us ∗ (((y.S + 1248#64) ↦₆₄ g'.x.env.eb) ∗
      ((g'.x.env.eb ↦₆₄* g'.x.env.ews) ∗ Rest)) := by
  have hR2 : ∀ B : BitVec 64, (KView.withEnv W).envCells y.S B g'.x.env = EnvCells y.S g'.x.env := fun _ => rfl
  simp only [Mem, KCells, StoreCells2, hR2, EnvCells, sepConj_assoc]
  simp only [fun a c => sepConj_left_comm a (g'.x.env.eb ↦₆₄* g'.x.env.ews) c]
  simp only [fun a c => sepConj_left_comm a ((y.S + 1248#64) ↦₆₄ g'.x.env.eb) c]
  simp only [fun a c => sepConj_left_comm a (X86WP.Heap.pointsToWords32 y.B g'.x.img.us) c]
  exact ⟨_, rfl⟩

set_option maxHeartbeats 8000000 in
theorem r_ph {k0 : Nat} (hk : XInfixAt WmCode.code_wm_run k0) {post : MachineState → Prop} (S : Handle) (i : Nat) (x : Handle)
    {g : G W} {q₀ : MachineData} (h : Facts L hs K C wm n y t b M .disp g q₀) (g' : G W) (z : Handle) (e : Nat) (cur : Handle) (acc : List Handle) :
    (ocuts L K C wm n y R ra t b S i x g).Region post (.ph g' z e cur acc) := by
  xenter hk
  obtain ⟨ho, hdi, hsi, hdx, hcx, hfn, hargs, hlz, hlc, hbd⟩ := hpre
  obtain ⟨h14, h15, hB, hS, hA, hA2, hacc⟩ := ho.regs h
  have hok := ho.fway.rep.1
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hlc
  obtain ⟨-, hc3, -, hcl, hc32⟩ := ConLecheX86.F2.Prove.F7.Infer.Body.App.live_facts hok hlc
  have henv : EnvRep g'.σ.store y.fe g'.x.img g'.x.env := ho.fway.rep.2.2.1.1
  have heA : EnvAcc g'.x.env := hacc.2.2.1
  obtain ⟨hwE0, hwE1, hwE2, hwE3⟩ := heA
  obtain rfl := ho.fway.rbp
  obtain ⟨-, -, -, -, ht32⟩ := ConLecheX86.F2.Prove.F7.Infer.Body.App.live_facts hok (by obtain ⟨_, hv⟩ := ho.view; rw [LiveE, hv]; rfl : LiveE g'.σ.store g'.s.t)
  have hbn : s.regs.rbx.toBitVec.toNat = g'.s.t := by rw [ho.rbx, BitVec.toNat_ofNat]; omega
  have hpn : ∀ q' : MachineData, (q'.regs.rbp = s.regs.rbp ∧ q'.regs.rsp = s.regs.rsp ∧ q'.df = s.df ∧ q'.regs.r14 = s.regs.r14 ∧ q'.regs.r15 = s.regs.r15) →
      (q'.regs.rbx = s.regs.rbx ∧ q'.regs.r13 = s.regs.r13 ∧ q'.regs.r12 = s.regs.r12) →
      openRest (runP K C n y) g'.s S i z e g'.σ = openBuild (runP K C n y) g'.s g'.σ →
      ExitS (fun a s' => Runs a s' ((ocuts L K C wm n y R ra t s.regs.rbp.toBitVec S i x g).Tgt post (2 ^ 43))) (Kraken.Labels.label! "wm_run__pn") q'
        (SepProp.Satisfies (Mem y R ra t s.regs.rbp.toBitVec g')) := by
    intro q' h1 h2 h3
    xcut (.pn g')
    · exact ho.at' h3 h1 h2
    · exact hm
  obtain ⟨Rest, hM⟩ := mem_split y R ra t s.regs.rbp.toBitVec g'
  show wpS _ _ _ _ (SepProp.Satisfies (Mem y R ra t s.regs.rbp.toBitVec g'))
  clear hmem
  rw [hM] at hpn ⊢
  rw [← h14, ← h15] at hpn ⊢
  xstep 4
  case ht =>
    rename_i h4
    rw [hdx] at h4
    have ht4 := ConLecheX86.F2.Prove.F7.ReduceProj.tag8_not hok.arena hv (c := 4) (by decide) h4
    exact hpn _ ⟨rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ (rest_other hfn hv (by rintro c us rfl; exact ht4 rfl))
  rename_i h4
  rw [hdx] at h4
  have ht4 := ConLecheX86.F2.Prove.F7.ReduceProj.tag8_is hok.arena hv (c := 4) (by decide) h4
  obtain ⟨nm, us, rfl⟩ : ∃ nm us, v = .const nm us := by cases v <;> simp [tagOf] at ht4 <;> exact ⟨_, _, rfl⟩
  clear h4 ht4
  obtain ⟨l, hls, hcount, hus4, hus32, hnm32, vn, hvn⟩ := ConLecheX86.F2.Prove.F7.ReduceProj.const_ls hok hv
  have hlen : g'.σ.store.lsLen? us = some l.length := by simp only [Store.lsLen?, hls, Option.map_some]
  obtain ⟨-, hfl, -, hsp8, -⟩ := ConLecheX86.Prove.Store.live_facts2 hok hv
  have h8u : (Node.e (NodeE.const nm us)).units = 8 := by first | rfl | simp [Node.units, Node.small, Node.words]
  rw [h8u] at hsp8
  obtain ⟨hu2, hu3⟩ := u64At_pack (show u64At g'.x.img.us (cur + 2) = pack nm us from hfl) hnm32 hus32
  obtain ⟨hS2, -, -, -, hS32, -, htl, hi64, hS6, vS, hvS⟩ := proj_words hok ho.view.choose_spec
  have hno : ¬ Fits g'.x.img.us g'.x.env.ews S i nm l.length acc.length → openRest (runP K C n y) g'.s S i z e g'.σ = openBuild (runP K C n y) g'.s g'.σ :=
    fun hF => rest_no (P := runP K C n y) hfn hv hargs henv hvn hvS hlen hF
  have hnmb : nm + 5 < g'.x.img.us.length := ConLecheX86.F2.Prove.Env.name_word_lt hok hvn
  have hSb : S + 5 < g'.x.img.us.length := ConLecheX86.F2.Prove.Env.name_word_lt hok hvS
  obtain ⟨rn, hrn⟩ : ∃ rn, rn = BitVec.ofNat 64 nm := ⟨_, rfl⟩
  have hrnN : rn.toNat = nm := by rw [hrn]; exact ofNat_toNat32 hnm32
  have hrnb : rn.toNat + 5 < g'.x.img.us.length := by rw [hrnN]; exact hnmb
  have hax : BitVec.setWidth 64 (g'.x.img.us.getD (cur + 2) 0#32) = rn := by
    rw [show g'.x.img.us.getD (cur + 2) 0#32 = BitVec.ofNat 32 nm from hu2, hrn]; exact zx hnm32
  have hetl := henv.et_le
  have hcap := henv.ews_cap
  rw [hdx, hax]
  obtain ⟨oc, hoc⟩ : ∃ oc, oc = nw g'.x.img.us nm := ⟨_, rfl⟩
  have hoc32 : oc < 2 ^ 32 := hoc ▸ nw_ltU _ _
  xstep 5
  case ht =>
    rename_i hz
    rw [hrnN] at hz
    exact hpn _ ⟨rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ (hno fun hF => hF.1 (by rw [nw_eqU]; exact u32_eqU hz))
  rename_i hz
  rw [hrnN] at hz
  have hc0 : nw g'.x.img.us nm ≠ 0 := by rw [nw_eqU]; exact u32_neU hz
  obtain ⟨cc, -, -, rc, -, -⟩ := found henv hvn hc0
  rw [← hoc] at rc
  have hb1 : oc + 6 ≤ g'.x.env.ews.length := by have := rc.1; omega
  clear hz
  rw [hrnN, sw_nwU, ← hoc]
  xstep 3
  case ht =>
    rename_i hz
    rw [idx_o hoc32] at hz
    exact hpn _ ⟨rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ (hno fun hF => byte_not (by decide) hz (hoc ▸ hF.2.1))
  rename_i hz
  rw [idx_o hoc32] at hz
  have hc1 : kindOf g'.x.env.ews oc = 5 := byte_is (by decide) hz
  clear hz
  obtain ⟨rS, hrS⟩ : ∃ rS, rS = BitVec.ofNat 64 S := ⟨_, rfl⟩
  have hrSN : rS.toNat = S := by rw [hrS]; exact ofNat_toNat32 hS32
  have hrSb : rS.toNat + 5 < g'.x.img.us.length := by rw [hrSN]; exact hSb
  have haS : BitVec.setWidth 64 (g'.x.img.us.getD (g'.s.t + 2) 0#32) = rS := by rw [hS2, hrS]; exact zx hS32
  rw [hbn, haS]
  obtain ⟨os, hos⟩ : ∃ os, os = nw g'.x.img.us S := ⟨_, rfl⟩
  have hos32 : os < 2 ^ 32 := hos ▸ nw_ltU _ _
  xstep 4
  case ht =>
    rename_i hz
    rw [hrSN] at hz
    exact hpn _ ⟨rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ (hno fun hF => hF.2.2.1 (by rw [nw_eqU]; exact u32_eqU hz))
  rename_i hz
  rw [hrSN] at hz
  have hc2 : nw g'.x.img.us S ≠ 0 := by rw [nw_eqU]; exact u32_neU hz
  clear hz
  obtain ⟨cS, -, -, rS2, -, hpb⟩ := found henv hvS hc2
  rw [← hos] at rS2 hpb
  have hb2 : os + 6 ≤ g'.x.env.ews.length := by have := rS2.1; omega
  rw [hrSN, sw_nwU, ← hos]
  xstep 3
  case ht =>
    rename_i hz
    rw [idx_o hos32] at hz
    exact hpn _ ⟨rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ (hno fun hF => byte_not (by decide) hz (hos ▸ hF.2.2.2.1))
  rename_i hz
  rw [idx_o hos32] at hz
  have hc3' : kindOf g'.x.env.ews os = 4 := byte_is (by decide) hz
  clear hz
  obtain ⟨q, hq⟩ : ∃ q, q = fld (g'.x.env.ews.getD (os + 1) 0#64) 32 32 := ⟨_, rfl⟩
  have hq32 : q < 2 ^ 32 := by rw [hq]; exact Nat.mod_lt _ (by decide)
  have hqb : q < g'.x.env.ews.length := by
    have h1 : fld (g'.x.env.ews.getD (os + 1) 0#64) 32 32 + ConLecheX86.Prove.Env.listWords cS.cv.lps.length ≤ g'.x.env.et := rS2.2.2.1.1
    rw [← hq] at h1
    unfold ConLecheX86.Prove.Env.listWords at h1; omega
  rw [ofNat_toNat32 hos32, hi_ofNat, ← hq]
  have hd4 : s.regs.rdx.toBitVec.toNat + 4 ≤ g'.x.img.us.length := by rw [hdx]; omega
  obtain ⟨ru, hru⟩ : ∃ ru, ru = BitVec.ofNat 64 us := ⟨_, rfl⟩
  have hruN : ru.toNat = us := by rw [hru]; exact ofNat_toNat32 hus32
  have hrub : ru.toNat + 4 ≤ g'.x.img.us.length := by rw [hruN]; exact hus4
  have hau : BitVec.setWidth 64 (g'.x.img.us.getD (cur + 3) 0#32) = ru := by
    rw [show g'.x.img.us.getD (cur + 3) 0#32 = BitVec.ofNat 32 us from hu3, hru]; exact zx hus32
  xstep 2
  obtain ⟨m', hm'⟩ : ∃ m', m' = fld (g'.x.env.ews.getD q 0#64) 0 32 := ⟨_, rfl⟩
  have hm32 : m' < 2 ^ 32 := by rw [hm']; exact Nat.mod_lt _ (by decide)
  have hl64 : l.length < 2 ^ 64 := ConLecheX86.F2.Prove.F7.ReduceProj.ls_len_lt hok hls
  have hF5 : Fits g'.x.img.us g'.x.env.ews S i nm l.length acc.length → l.length = m' := fun hF => by
    have h5 := hF.2.2.2.2.1
    rw [← hos] at h5
    rw [h5, hm', hq]; rfl
  rw [hdx, hau, idx_o hq32, sw_ofNat, ← hm']
  xstep 5
  case ht =>
    rename_i hz
    rw [hruN, hcount] at hz
    refine hpn _ ⟨rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ (hno fun hF => ?_)
    rw [hF5 hF] at hz; simp at hz
  case ht =>
    rename_i hz
    rw [idx_o5 hos32] at hz
    exact hpn _ ⟨rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ (hno fun hF => hF.2.2.2.2.2.1 (hos ▸ sw32_eq hz))
  rename_i hz1 _ hz2
  rw [hruN, hcount] at hz1
  have hl : l.length = m' := by
    have := congrArg BitVec.toNat hz1
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this; omega
  rw [idx_o5 hos32] at hz2
  have hc5 : c5Of g'.x.env.ews os ≠ 0 := sw32_ne hz2
  clear hz1 hz2
  have hpb := hpb hc3' hc5
  obtain ⟨p, hp⟩ : ∃ p, p = c5Of g'.x.env.ews os := ⟨_, rfl⟩
  have hp32 : p < 2 ^ 32 := by rw [hp]; exact lo32_lt _
  rw [← hp] at hpb
  rw [idx_o5 hos32, sw_c5, ← hp]
  have hS6' : u64At g'.x.img.us (s.regs.rbx.toBitVec.toNat + 6) = BitVec.ofNat 64 i := by rw [hbn]; exact hS6
  have hi1 := fld_hi_lt (g'.x.env.ews.getD p 0#64)
  have hi2 := lo32_lt (g'.x.env.ews.getD (p + 1) 0#64)
  have ix1 : (BitVec.ofNat 64 p * 8#64 + 8#64).toNat / 8 = p + 1 := idx_k (k := 1) hp32 (by decide)
  have hF7 : Fits g'.x.img.us g'.x.env.ews S i nm l.length acc.length → fld (g'.x.env.ews.getD p 0#64) 0 32 = nm ∧
      acc.length = fld (g'.x.env.ews.getD (p + 1) 0#64) 0 32 + fld (g'.x.env.ews.getD p 0#64) 32 32 ∧ i < fld (g'.x.env.ews.getD p 0#64) 32 32 := fun hF => by
    have h7 := hF.2.2.2.2.2.2
    rw [← hos, ← hp] at h7; exact h7
  xstep 12
  case ht =>
    rename_i hz
    rw [idx_o hp32] at hz
    refine hpn _ ⟨rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ (hno fun hF => ?_)
    rw [(low_eq hrnN hnm32).2 (hF7 hF).1] at hz; simp at hz
  case ht =>
    rename_i hz
    rw [ix1, ofNat_toNat32 hp32, hi_ofNat, sw_ofNat] at hz
    refine hpn _ ⟨rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ (hno fun hF => ?_)
    have : s.regs.rcx.toBitVec = BitVec.ofNat 64 (fld (g'.x.env.ews.getD p 0#64) 32 32) + BitVec.ofNat 64 (fld (g'.x.env.ews.getD (p + 1) 0#64) 0 32) := by
      apply BitVec.eq_of_toNat_eq
      rw [hcx, (hF7 hF).2.1]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [this] at hz; simp at hz
  case ht =>
    rename_i hz
    rw [hS6', ofNat_toNat32 hp32, hi_ofNat] at hz
    refine hpn _ ⟨rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ (hno fun hF => ?_)
    have h9 := (hF7 hF).2.2
    simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not] at hz
    omega
  · rename_i hz1 hz2 hz3
    xrun hk stops ["wm_run__pt"]
    rw [idx_o hp32] at hz1
    rw [ix1, ofNat_toNat32 hp32, hi_ofNat, sw_ofNat] at hz2
    rw [hS6', ofNat_toNat32 hp32, hi_ofNat] at hz3
    have f7 := (low_eq hrnN hnm32).1 hz1
    have f8 : acc.length = fld (g'.x.env.ews.getD (p + 1) 0#64) 0 32 + fld (g'.x.env.ews.getD p 0#64) 32 32 := by
      have h1 := congrArg BitVec.toNat hz2
      rw [hcx] at h1
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h1; omega
    have f9 : i < fld (g'.x.env.ews.getD p 0#64) 32 32 := by
      simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at hz3; omega
    clear hz1 hz2 hz3
    have hF : Fits g'.x.img.us g'.x.env.ews S i nm l.length acc.length := by
      refine ⟨hc0, by rw [← hoc]; exact hc1, hc2, by rw [← hos]; exact hc3', ?_, ?_⟩
      · rw [← hos, hl, hm', hq]; rfl
      · rw [← hos, ← hp]; exact ⟨hp ▸ hc5, f7, f8, f9⟩
    obtain ⟨-, cT, hcT, htyT⟩ := ctorField_yes henv hvn hvS hlen hF
    have hlt : LiveE g'.σ.store (tyOf g'.x.img.us g'.x.env.ews nm) := htyT ▸ ho.fway.rep.2.2.1.types.live hcT
    have hnp : npOf g'.x.img.us g'.x.env.ews S = fld (g'.x.env.ews.getD (p + 1) 0#64) 0 32 := by unfold npOf; rw [← hos, ← hp]; rfl
    have ix2 : (BitVec.ofNat 64 oc * 8#64 + 16#64).toNat / 8 = oc + 2 := idx_k (k := 2) hoc32 (by decide)
    xcut (.pt g' z e acc (npOf g'.x.img.us g'.x.env.ews S + i) (fld (g'.x.env.ews.getD p 0#64) 32 32 - i) acc.length (tyOf g'.x.img.us g'.x.env.ews nm))
    · refine ⟨ho.at' (rest_yes (P := runP K C n y) hfn hv hargs henv hvn hvS hlen hF) ⟨rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩, hdi, hsi, ?_, ?_, ?_, hargs, hlz, hlt, by omega,
        hbd, by omega, by omega, by rw [hnp]; omega⟩
      · show BitVec.setWidth 64 (BitVec.setWidth 32 (g'.x.env.ews.getD ((BitVec.ofNat 64 oc * 8#64 + 16#64).toNat / 8) 0#64)) = _
        rw [ix2, sw_ofNat, hoc]; rfl
      · show s.regs.rcx.toBitVec = _
        apply BitVec.eq_of_toNat_eq; rw [hcx, BitVec.toNat_ofNat]; omega
      · show BitVec.setWidth 64 (BitVec.setWidth 32 (g'.x.env.ews.getD (BitVec.ofNat 64 p).toNat 0#64 >>> 32)) - u64At g'.x.img.us (s.regs.rbx.toBitVec.toNat + 6) = _
        rw [hS6', ofNat_toNat32 hp32, hi_ofNat]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    · show SepProp.Satisfies (Mem y R ra t s.regs.rbp.toBitVec g') _
      rw [hM, ← h14, ← h15]; exact hm
    · have : @LT.lt Nat _ acc.length (2 ^ 32) := hbd
      omega

end ConLecheX86.F2.Prove.Head.POpen
