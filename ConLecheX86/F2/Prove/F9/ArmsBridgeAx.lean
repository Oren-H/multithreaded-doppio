import ConLecheX86.F2.Prove.F9.ArmsWholeStated
import ConLecheX86.F2.Prove.F9.PinsB.Forms
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Hand.F2.Prove.F9.ArmsIface2R
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeR

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms
open ConLecheX86.F2.Prove.F9.IfaceWhole
open ConLecheX86.Prove.F9.IfaceWhole (AccW sat_pure_ofW)
open ConLecheX86.Prove.View hiding WholeImg WholeCells WholeRep WholeAcc WholeLaws wholeKView wEnvCells wEnvOK
  wEnvAcc wEnv wT wTGeom KeptW keptCellsW keptAccW keptGeomW KeptOKW keptOKW
open_if_ns ConLecheX86.F2.Prove.View
open ConLecheX86.Prove.Store (StoreCells2 StoreImgOK2)
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells DeclAcc LpsAt)

namespace ConLecheX86.F2.Prove.F9.Arms.BridgeAx
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.Arms

open ConLecheX86.F2.Prove.F9.Arms.Whole

/-! ## The consequence rule with the callee's `res` in the post step -/

open Std Std.ExtHashMap in
theorem meets_refine_res [XHost] {α β : Type} {c1 : Contract α} {c2 : Contract β} {d : Nat} {entry : Int64}
    (h : c1.Meets d entry)
    (hpre : ∀ (y : β) (t : MachineData) (m : Mem 64) (R : SepProp), c2.args y t.noMem →
      c2.acc y t.noMem → m ⊨ c2.pre y t.noMem ∗ R →
      ∃ (x : α) (F : SepProp), (c2.pre y t.noMem ⊢ c1.pre x t.noMem ∗ F) ∧ c1.args x t.noMem ∧
        c1.acc x t.noMem ∧
        (∀ s, c1.res x t.noMem s → c1.post x t.noMem s ∗ F ⊢ c2.post y t.noMem s) ∧
        (∀ s, c1.res x t.noMem s → c2.res y t.noMem s) ∧
        (∀ a s, c1.ends x t.noMem a s → c2.ends y t.noMem a s)) :
    c2.Meets d entry := by
  intro y R ra t hcall hargs hacc hstk
  obtain ⟨hal, hdf, hm⟩ := hcall
  have hsat : t.dmem ⊨ c2.pre y t.noMem ∗ R := satisfies_of_sep_right (sep_mono (fun _ h => h)
    (fun _ h => satisfies_of_sep_right h) hm)
  obtain ⟨x, F, hpe, hxa, hxacc, hpo, hres, hends⟩ := hpre y t t.dmem R hargs hacc hsat
  have e1 : c2.pre y t.noMem ∗ R ⊢ c1.pre x t.noMem ∗ (F ∗ R) := by
    rw [← sepConj_assoc]; exact sepConj_mono_left hpe
  refine h.use (x := x) (R := F ∗ R) ⟨hal, hdf, sep_mono (fun _ h => h)
    (fun _ h => sep_mono (fun _ h => h) (fun _ h => SepProp.Satisfies.mono e1 h) h) hm⟩ hxa hxacc hstk ?_
  intro st ho
  apply Eventually.done
  rcases ho with ⟨hpc, ⟨h1, h2, h3, hmem⟩, hk, hr⟩ | ⟨he, hany⟩
  · refine Or.inl ⟨hpc, ⟨h1, h2, h3, sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => h)
      (fun _ h => SepProp.Satisfies.mono ?_ h) h) hmem⟩, hk, hres _ hr⟩
    rw [← sepConj_assoc]; exact sepConj_mono_left (hpo _ hr)
  · refine Or.inr ⟨hends _ _ he, SepProp.Satisfies.mono ?_ hany⟩
    rw [← sepConj_assoc]; exact sepConj_mono_left (entails_anyHeap _)

/-! ## Small facts -/

/-- A pure part in the middle of a satisfied conjunction holds. -/
theorem sat_pure_mid {φ : Prop} {P Q R : SepProp} {m : Mem 64} (h : m ⊨ (P ∗ (⌜φ⌝ ∗ Q)) ∗ R) : φ := by
  rw [sepConj_left_comm] at h
  exact sat_pure_ofW h

/-- A pure part in the middle of the left side of an entailment may be assumed. -/
theorem pull_pure {φ : Prop} {P Q T : SepProp} (h : φ → P ∗ Q ⊢ T) : P ∗ (⌜φ⌝ ∗ Q) ⊢ T := by
  rw [sepConj_left_comm]
  exact pure_elim h

/-- The native answer register (`rax` = 1 or 0) is the arms' (`eax` nonzero exactly for `true`). -/
theorem resZ_of_resB {τ : Type} {b : Bool} {u : τ} {s : MachineData} (h : PinsB.resB b s) : resZ b u s := by
  unfold PinsB.resB at h
  unfold resZ
  rw [h]
  cases b <;> decide

theorem decCV_some {st : Store} {cv : CValH} (h1 : (st.decodeN cv.name).isSome = true)
    (h2 : (st.decNs cv.lps).isSome = true) (h3 : (st.decodeE cv.type).isSome = true) :
    ∃ v, st.decCV cv = some v := by
  obtain ⟨N, hN⟩ := Option.isSome_iff_exists.mp h1
  obtain ⟨ls, hls⟩ := Option.isSome_iff_exists.mp h2
  obtain ⟨T, hT⟩ := Option.isSome_iff_exists.mp h3
  exact ⟨⟨N, ls, T⟩, by simp [Store.decCV, hN, hls, hT]⟩

/-- `List.mapM` in `Option`: every result comes from an argument, every argument gives a result. -/
theorem mapM_mem {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys →
      (∀ y ∈ ys, ∃ x ∈ xs, f x = some y) ∧ (∀ x ∈ xs, ∃ y ∈ ys, f x = some y)
  | [], ys, h => by
    simp at h
    subst h
    simp
  | a :: xs, ys, h => by
    cases hb : f a with
    | none => simp [hb] at h
    | some b =>
      cases hbs : xs.mapM f with
      | none => simp [hb, hbs] at h
      | some bs =>
        simp [hb, hbs] at h
        subst h
        obtain ⟨h1, h2⟩ := mapM_mem hbs
        refine ⟨fun y hy => ?_, fun x hx => ?_⟩
        · rcases List.mem_cons.mp hy with rfl | hy
          · exact ⟨a, List.mem_cons.mpr (Or.inl rfl), hb⟩
          · obtain ⟨x, hx, hfx⟩ := h1 y hy
            exact ⟨x, List.mem_cons.mpr (Or.inr hx), hfx⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact ⟨b, List.mem_cons.mpr (Or.inl rfl), hb⟩
          · obtain ⟨y, hy, hfy⟩ := h2 x hx
            exact ⟨y, List.mem_cons.mpr (Or.inr hy), hfy⟩

/-- **The lookup by handle is the lookup by name** at a table view with no overlay (`EnvOKV.find`), from the
environment's bytes' meaning (`EnvRep`: `own_decl`, `name`, `word`, `off_len`, `decl_name`) and hash-consing
(`decodeN_inj` under `st.WF`): a declared name's number `i + 1` points at the one constant of that name; an
undeclared name names no constant. -/
theorem find_of_rep {st : Store} {E : EnvT} {wk : Wk} {img e} (hwf : st.WF)
    (hR : ConLecheX86.F2.Prove.Env.EnvRep st (EnvV.ofT E wk) img e) {env : Env}
    (hd : (EnvV.ofT E wk).decode st = some env) (n : Handle) (N : Name) (hN : st.decodeN n = some N) :
    ((EnvV.ofT E wk).findV st n).bind st.decCI = env.find? N := by
  have hfv : (EnvV.ofT E wk).findV st n = E.findH st n := by simp [EnvV.findV, EnvV.ofT]
  rw [hfv]
  cases hcs : E.consts.toList.mapM st.decCI with
  | none => simp [EnvV.decode, EnvT.decode, EnvV.ofT, hcs] at hd
  | some cs =>
  cases hts : E.tables.toList.mapM st.decPT with
  | none => simp [EnvV.decode, EnvT.decode, EnvV.ofT, hcs, hts] at hd
  | some ts =>
  have henv : env = ⟨cs.reverse, ts.reverse⟩ := by
    simp [EnvV.decode, EnvT.decode, EnvV.ofT, hcs, hts] at hd
    first | exact hd.symm | exact hd
  subst henv
  show _ = cs.reverse.find? (fun c => c.name == N)
  have key : ∀ x ∈ cs, x.name = N →
      ∃ k c, E.consts[k]? = some c ∧ st.decCI c = some x ∧ st.declOf n = k + 1 := by
    intro x hx hxN
    obtain ⟨c, hc, hcx⟩ := (mapM_mem hcs).1 x hx
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hc
    have hk' : E.consts[k]? = some c := by simpa using hk
    have hname : c.cv.name = n :=
      ConLecheX86.Link.decodeN_inj hwf (by rw [ConLecheX86.Link.NatPins.decCI_name hcx, hxN]) hN
    refine ⟨k, c, hk', hcx, ?_⟩
    rw [← hname]
    exact hR.own_decl k c hk'
  rcases hdn : st.declOf n with _ | i
  ·
    have h0 : E.findH st n = none := by simp [EnvT.findH, hdn]
    rw [h0]
    symm
    show cs.reverse.find? (fun c => c.name == N) = none
    rw [List.find?_eq_none]
    intro x hx hp
    obtain ⟨k, c, -, -, hk⟩ := key x (List.mem_reverse.mp hx) (by simpa using hp)
    omega
  ·
    obtain ⟨v, hv⟩ := hR.decl_name n (by omega)
    have hoff := (hR.word n v hv).2 i hdn
    obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.mp hoff
    have hol : e.off.length = E.consts.size := hR.off_len
    have hi : i < E.consts.size := by omega
    obtain ⟨c, hc⟩ : ∃ c, E.consts[i]? = some c := ⟨E.consts[i], by simp [hi]⟩
    have hfH : E.findH st n = some c := by simp [EnvT.findH, hdn, hc]
    obtain ⟨ci, hcim, hci⟩ := (mapM_mem hcs).2 c (List.mem_iff_getElem?.mpr ⟨i, by simpa using hc⟩)
    have hcn : c.cv.name = n := hR.name n v i c hv hdn hc
    have hciN : ci.name = N := by
      have h1 := ConLecheX86.Link.NatPins.decCI_name hci
      rw [hcn, hN] at h1
      exact (Option.some.inj h1).symm
    rw [hfH]
    show st.decCI c = _
    rw [hci]
    cases hf : cs.reverse.find? (fun c => c.name == N) with
    | none =>
      exact (List.find?_eq_none.mp hf ci (List.mem_reverse.mpr hcim) (by simp [hciN])).elim
    | some y =>
      have hy := List.mem_of_find?_eq_some hf
      have hpy : y.name = N := by simpa using List.find?_some hf
      obtain ⟨k, c', hk, hcy, hkn⟩ := key y (List.mem_reverse.mp hy) hpy
      have hki : k = i := by omega
      subst hki
      rw [hc] at hk
      cases hk
      rw [hci] at hcy
      exact hcy

/-- **The view's invariant at the boundary view** (`EnvOKV`), from the store's well-formedness (`StoreImgOK.wf`), the
environment's bytes' meaning (`EnvOKW.rep`), the table's decode (`EnvOKW.envDec`) and the well-known names'
decode. -/
theorem okv_of {L2 : Lim2} {σ : St L2} {img e} (hwf : σ.rs.store.WF)
    (hR : ConLecheX86.F2.Prove.Env.EnvRep σ.rs.store (fvW σ) img e)
    (hD : ConLecheX86.Prove.F7.EnvDec σ.rs.store (fvW σ)) (hwk : WkOK σ.rs.store σ.wk) :
    ∃ env, EnvOKV σ.rs.store (fvW σ) env := by
  obtain ⟨e0, he0⟩ := Option.isSome_iff_exists.mp hD
  have he1 : σ.env.decode σ.rs.store = some e0 := he0
  have hR' : ConLecheX86.F2.Prove.Env.EnvRep σ.rs.store (EnvV.ofT σ.env σ.wk) img e := hR
  cases hd : (fvW σ).decode σ.rs.store with
  | none => simp [EnvV.decode, fvW, EnvV.ofT, he1] at hd
  | some E => exact ⟨E, ⟨hd, fun n N hN => find_of_rep hwf hR' hd n N hN, hwk⟩⟩

/-! ## The cells -/

section
variable [XHost] {L2 : Lim2} (O : Outer L2)

/-- DECL / BLOCK's cells besides BLOCK's words: the six state words and DECL's words. -/
def DeclRest (S : BitVec 64) (d : DeclImg) : SepProp :=
  ((S + 1080#64) ↦₆₄ d.db) ∗ ((S + 1088#64) ↦₆₄ BitVec.ofNat 64 d.n) ∗
    ((S + 1096#64) ↦₆₄ BitVec.ofNat 64 d.cap) ∗ ((S + 1112#64) ↦₆₄ d.bb) ∗
    ((S + 1120#64) ↦₆₄ BitVec.ofNat 64 d.top) ∗ ((S + 1128#64) ↦₆₄ BitVec.ofNat 64 d.bcap) ∗
    (d.db ↦₆₄* d.dw)

end

variable [XHost] {L2 : Lim2} (O : Outer L2) {rd : Parse.LineReader} {room : Parse.Room} {cap : Nat} {preB : ByteArray}
  (L : IfaceWholeLawsR L2 rd room cap preB) {l : Int64}

/-- **The hypothesis** (gaps C's WkOK and D of the module doc): the H area's meaning gives the well-known names'
decode (`EnvOKV.wk`) and the pin view (`PRep.pins`). Proved below (`hGap`) from `HOKW`'s fields `wkOK`, `bi`. -/
def HGap : Prop :=
  ∀ (fe : EnvV) (st : Store) (hs : List (BitVec 32)), hOKW fe st hs →
    WkOK st fe.wk ∧ ConLecheX86.Prove.F9.Pin.PinsOK st hs

/-! ## The three value checks -/

/-! ## The bridges as stated, on the H area's meaning `HOKW` -/

omit [XHost] in
theorem hGap : HGap := fun _ _ _ h => ⟨h.wkOK, h.bi⟩

end ConLecheX86.F2.Prove.F9.Arms.BridgeAx
