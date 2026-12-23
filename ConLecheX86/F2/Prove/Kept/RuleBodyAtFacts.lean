import ConLecheX86.F2.Prove.Kept.RuleBodyAtC
import ConLecheX86.F2.Prove.Kept.RuleBodyAtCode
import ConLecheX86.Prove.F5c.ILPTop
import ConLecheX86.Prove.Store.WordsSub
import X86WP.Loop.Tactic
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F9.PinsB.Iface
import ConLecheX86.F2.Prove.F9.PinsC.Iface
import ConLecheX86.F2.Prove.Kept.LeqvGet
import ConLecheX86.F2.Prove.Kept.RuleGet
import ConLecheX86.F2.Prove.Kept.RulePutC
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F7 (cStackSlack LimitCell)
open ConLecheX86.F2.Prove.F7 (StoreStep2)
open ConLecheX86.F2.Prove.Env (EnvRep)
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvAcc FuelCell envFindC CRecAt CRecOK ListAt u32At RuleAt
  KindAt)
open ConLecheX86.Prove.F5c (StackCells StackFit WalkCells)

namespace ConLecheX86.F2.Prove.Kept.RBA.Facts
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Kept ConLecheX86.Prove.Kept.RBA

open ConLecheX86.Prove.Kept (DImg DOK DCells ruleRead ruleHash keyW)
open_if_ns ConLecheX86.F2.Prove.Kept.RBA

def cB (e : EnvImg) : Bool → BitVec 64 | false => e.eb | true => e.rb
def cW (e : EnvImg) : Bool → List (BitVec 64) | false => e.ews | true => e.rws
def cL (e : EnvImg) : Bool → Nat | false => e.et | true => e.rt

def cRest (S : BitVec 64) (e : EnvImg) : Bool → SepProp
  | false => ((S + 1248#64) ↦₆₄ e.eb) ∗ ((S + 1256#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.et))) ∗
    ((S + 1264#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.ews.length))) ∗
    ((S + 536#64) ↦₆₄ BitVec.ofNat 64 e.n) ∗ ((S + 544#64) ↦₆₄ (e.rb + BitVec.ofNat 64 (8 * e.rt))) ∗
    ((S + 1392#64) ↦₆₄ e.rb) ∗ ((S + 1400#64) ↦₆₄ e.ob) ∗ ((S + 1448#64) ↦₆₄ e.mb) ∗
    (e.ob ↦₆₄* e.ows) ∗ (e.mb ↦₆₄* e.mws) ∗ (e.rb ↦₆₄* e.rws)
  | true => ((S + 1248#64) ↦₆₄ e.eb) ∗ ((S + 1256#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.et))) ∗
    ((S + 1264#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.ews.length))) ∗
    ((S + 536#64) ↦₆₄ BitVec.ofNat 64 e.n) ∗ ((S + 544#64) ↦₆₄ (e.rb + BitVec.ofNat 64 (8 * e.rt))) ∗
    ((S + 1392#64) ↦₆₄ e.rb) ∗ ((S + 1400#64) ↦₆₄ e.ob) ∗ ((S + 1448#64) ↦₆₄ e.mb) ∗
    (e.eb ↦₆₄* e.ews) ∗ (e.ob ↦₆₄* e.ows) ∗ (e.mb ↦₆₄* e.mws)

theorem env_to_split (S : BitVec 64) (e : EnvImg) (ovl : Bool) :
    EnvCells S e ⊢ (cB e ovl ↦₆₄* cW e ovl) ∗ cRest S e ovl := by
  cases ovl <;> (simp only [EnvCells, cRest, cB, cW]; xent)

theorem env_of_split (S : BitVec 64) (e : EnvImg) (ovl : Bool) :
    ((cB e ovl ↦₆₄* cW e ovl) ∗ cRest S e ovl) ⊢ EnvCells S e := by
  cases ovl <;> (simp only [EnvCells, cRest, cB, cW]; xent)

theorem crec_split {e : EnvImg} {c : CInfoH} {rax rdx : BitVec 64} (h : CRecAt e c rax rdx) :
    ∃ ovl o, rax = cB e ovl + BitVec.ofNat 64 (8 * o) ∧ rdx = cB e ovl ∧ CRecOK (cW e ovl) (cL e ovl) o c := by
  obtain ⟨o, ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩⟩ := h
  · exact ⟨false, o, h1, h2, h3⟩
  · exact ⟨true, o, h1, h2, h3⟩

theorem cgeom {st : Store} {V : EnvV} {img : StoreImg2} {e : EnvImg} (hr : EnvRep st V img e) (ovl : Bool) :
    cL e ovl ≤ (cW e ovl).length ∧ 0 < (cB e ovl).toNat ∧ (cB e ovl).toNat + 8 * (cW e ovl).length ≤ 2 ^ 64 := by
  cases ovl
  · exact ⟨hr.et_le, hr.eb_geom.1, hr.eb_geom.2⟩
  · exact ⟨hr.rt_le, hr.rb_geom.1, (Nat.le_of_lt hr.rb_geom.2)⟩

theorem cacc [XHost] {e : EnvImg} (h : EnvAcc e) (ovl : Bool) : WrOK (cB e ovl) (8 * (cW e ovl).length) := by
  cases ovl
  · exact h.1
  · exact h.2.2.2

theorem crec_addr {b : BitVec 64} {L o : Nat} (hb : b.toNat + 8 * L ≤ 2 ^ 64) (ho : o + 6 ≤ L) :
    (b + BitVec.ofNat 64 (8 * o)).toNat = b.toNat + 8 * o := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

/-! ## Narrow compares -/

theorem sw8_k {w : BitVec 64} {k : Nat} (hk : k < 256) (h : BitVec.setWidth 8 w = BitVec.ofNat 8 k) :
    fld w 0 8 = k := by
  have h2 := congrArg BitVec.toNat h
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h2
  simp only [fld, Nat.pow_zero, Nat.div_one]
  omega

theorem crec_kind6 {ws : List (BitVec 64)} {lim o : Nat} {c : CInfoH} (h : CRecOK ws lim o c)
    (hk : fld (ws.getD o 0) 0 8 = 6) : ∃ cvF2 mI rP isK rules, c = .recInfo cvF2 mI rP isK rules := by
  obtain ⟨-, -, -, -, hK⟩ := h
  cases c with
  | recInfo cvF2 mI rP isK rules => exact ⟨_, _, _, _, _, rfl⟩
  | axiomInfo _ => simp only [KindAt] at hK; omega
  | thmInfo _ => simp only [KindAt] at hK; omega
  | defnInfo _ _ _ => simp only [KindAt] at hK; omega
  | indInfo _ _ => simp only [KindAt] at hK; omega
  | ctorInfo _ _ _ _ => simp only [KindAt] at hK; omega

/-! ## The scan -/

theorem find_at {rules : List RecRuleH} {cj i : Nat} (hi : i < rules.length)
    (hb : ∀ r ∈ rules.take i, (r.ctor == cj) = false) (hc : rules[i].ctor = cj) :
    rules.find? (fun r' => r'.ctor == cj) = some rules[i] := by
  conv => lhs; rw [← List.take_append_drop i rules]
  rw [List.find?_append, List.find?_eq_none.2 (fun r hr => by simp [hb r hr]), Option.none_or]
  rw [List.drop_eq_getElem_cons hi, List.find?_cons]
  simp [hc]

theorem take_succ_ne {rules : List RecRuleH} {cj i : Nat} (hi : i < rules.length)
    (hb : ∀ r ∈ rules.take i, (r.ctor == cj) = false) (hc : rules[i].ctor ≠ cj) :
    ∀ r ∈ rules.take (i + 1), (r.ctor == cj) = false := by
  intro r hr
  rw [List.take_add_one, List.mem_append] at hr
  rcases hr with hr | hr
  · exact hb r hr
  · rw [List.getElem?_eq_getElem hi] at hr
    simp only [Option.toList_some, List.mem_singleton] at hr
    subst hr; simpa using hc

/-! ## The λ walk -/

theorem view_of_node {st : Store} {h : Handle} {v : NodeE} (hn : st.node? h = some (.e v)) :
    st.viewE? h = some v := by
  simp [Store.viewE?, hn]

theorem lam_dec {st : Store} {h t b : Handle} (hv : st.viewE? h = some (.lam t b)) (hd : (st.decodeE h).isSome) :
    t < h ∧ b < h ∧ (st.decodeE b).isSome := by
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.1 hd
  rw [Store.decodeE.eq_def, hv] at hE
  simp only at hE
  split at hE
  · split at hE
    · rename_i ht hb
      obtain ⟨T, B, hT, hB, rfl⟩ := ConLecheX86.Link.opt2_eq_some.mp hE
      exact ⟨ht, hb, by rw [hB]; rfl⟩
    · cases hE
  · cases hE

theorem node_hdr {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} {v : Node}
    (hn : st.node? h = some v) : fld (hdrAt img.us h) 0 8 = tagOf v ∧ FieldsOK2 img.us h v := by
  obtain ⟨ent, hent, hev⟩ := node?_eq_some hn
  have := hok.arena.node h ent hent
  rw [hev] at this
  exact ⟨this.1.tag, this.2⟩

/-- Every expression node has at least three units: its unit `h + 2` lies in the arena. -/
theorem enode_words {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat}
    (hd : (st.decodeE h).isSome) : h + 3 ≤ img.us.length := by
  obtain ⟨v, hn⟩ := live_of_decodeE hd
  obtain ⟨ent, hent, hev⟩ := node?_eq_some hn
  have h1 : h + ent.node.units ≤ st.top := (hok.wf2.span h ent hent).2
  have h2 : st.top ≤ st.cap := hok.wf2.top_le
  have h4 : img.us.length = st.cap := hok.arena.len
  have h3 : 3 ≤ ent.node.words := by
    rw [hev]; cases v <;> simp only [Node.words] <;> (try split) <;> omega
  have h5 := Node.words_le_units ent.node
  omega

theorem lam_of_tag {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat}
    (hd : (st.decodeE h).isSome) (h6 : fld (hdrAt img.us h) 0 8 = 6) :
    ∃ t b, st.viewE? h = some (.lam t b) ∧ (img.us.getD (h + 2) 0#32).toNat = b ∧ (st.decodeE b).isSome := by
  obtain ⟨v, hn⟩ := live_of_decodeE hd
  have hv := view_of_node hn
  obtain ⟨htag, hf⟩ := node_hdr hok hn
  rw [h6] at htag
  have hh := (handle_bounds hok.wf2.toWF hn).2
  cases v with
  | lam t b =>
    obtain ⟨ht, hb, hdb⟩ := lam_dec hv hd
    refine ⟨t, b, hv, ?_, hdb⟩
    have hf' : img.us.getD (h + 2) 0#32 = BitVec.ofNat 32 b := hf.2
    have hc := hok.wf2.cap_le
    have hl : b < 2 ^ 32 := by have := Nat.lt_trans hb hh; simp only [Handle] at *; omega
    rw [hf', BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl]
  | _ => simp [tagOf] at htag

/-- A tag byte other than 6: not a λ, the walk stops at `h`. -/
theorem lamBody_stop {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat}
    (hd : (st.decodeE h).isSome) (h6 : fld (hdrAt img.us h) 0 8 ≠ 6) (n : Nat) :
    ConLecheX86.Model.Red.lamBodyS st (n + 1) h = some h := by
  obtain ⟨v, hn⟩ := live_of_decodeE hd
  have hv := view_of_node hn
  obtain ⟨htag, -⟩ := node_hdr hok hn
  unfold ConLecheX86.Model.Red.lamBodyS
  rw [hv]
  cases v with
  | lam t b => simp [tagOf] at htag; exact absurd htag h6
  | _ => rfl

theorem lamBody_step {st : Store} {h t b : Handle} (hv : st.viewE? h = some (.lam t b)) (n : Nat) :
    ConLecheX86.Model.Red.lamBodyS st (n + 1) h = ConLecheX86.Model.Red.lamBodyS st n b := by
  conv => lhs; unfold ConLecheX86.Model.Red.lamBodyS
  rw [hv]

end ConLecheX86.F2.Prove.Kept.RBA.Facts
