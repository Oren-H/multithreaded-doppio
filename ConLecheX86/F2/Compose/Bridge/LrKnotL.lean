import ConLecheX86.F2.Compose.Bridge.LrKnotWM
import ConLecheX86.F2.Prove.F7.InstLrLink
import ConLecheX86.F2.Prove.Head.InstLR

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.View
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.Store (StoreImg2)
open ConLecheX86.F2.Prove.F7.InstLr
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)

namespace ConLecheX86.F2.Compose.Bridge.LrKnot

/-- The table's constant of a name is the one of the name's link. -/
theorem named_link {st : Store} {fe : EnvV} {img : StoreImg2} {e : ConLecheX86.Prove.Env.EnvImg} (hr : ConLecheX86.F2.Prove.Env.EnvRep st fe img e)
    {n : Handle} {c : CInfoH} (h : named fe n c) : fe.base.findH st n = some c := by
  unfold named at h
  rw [List.find?_eq_some_iff_getElem] at h
  obtain ⟨hn, j, hj, hc, -⟩ := h
  have hjl : j < fe.base.consts.size := by simpa using hj
  have hc' : fe.base.consts[j]? = some c := by
    rw [Array.getElem?_eq_getElem hjl]
    simpa using hc
  have hnm : c.cv.name = n := by simpa using hn
  have hd := hr.own_decl j c hc'
  rw [hnm] at hd
  unfold EnvT.findH
  rw [hd]
  exact hc'

variable [XHost]

/-- **`inst_lr` as `wm_inst_l` calls it.** -/
theorem lrK_of_instLrK (M : LMap) {L2 : Lim2} (L : WholeLaws L2) {nd : Nat} (hnd : 232 ≤ nd) {entry : Int64}
    (h : (instLrK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)).Meets 0 entry) :
    (ConLecheX86.F2.Prove.Head.lrK ConLecheX86.Link.Head.LvS lrH (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) nd).Meets 0 entry := by
  refine Contract.Meets.refine h ?_
  intro y t _m _R hargs hacc _
  obtain ⟨⟨h14, h15, ⟨hdi, hsi, hdx, hcx, htop, hde⟩, hrep, hφ, hφ', hlo, hneed⟩, hL, hcs, hsat, hlbr, T, T', hT, hLv⟩ := hargs
  have hso := hrep.1
  have henv : ConLecheX86.F2.Prove.F7.EnvOKW y.fe y.σ.store y.x.img y.x.env := hrep.2.2.1
  have hlive : ∀ {v : Handle}, (y.σ.store.decodeE v).isSome → ConLecheX86.Prove.F7.LiveE y.σ.store v := by
    intro v hv
    obtain ⟨E, hE⟩ := Option.isSome_iff_exists.mp hv
    obtain ⟨w, hw⟩ := ConLecheX86.Link.IotaRec.viewE_isSome_of_decodeE hE
    unfold ConLecheX86.Prove.F7.LiveE; rw [hw]; rfl
  have hz : ∀ {v : Handle}, y.σ.store.lbr v = 0 → lbrCut y.σ.store v 0 = true := by
    intro v hv
    unfold lbrCut; rw [hv]; decide
  have hfit : (⟨y.a.L, y.a.e, y.a.top, y.a.cs⟩ : LrA).fits y.fe y.σ := by
    rcases hLv with ⟨h0, -⟩ | ⟨-, n, us, cv, x, hint, ks, ls, g1, g2, g3, g4, g5, -⟩
    · exact absurd h0 hL
    · obtain ⟨usL, k1, k2⟩ := decodeLs_view g4
      refine ⟨n, us, usL, .defnInfo cv x hint, g1, k1, named_link henv.rep g2, ?_, fun hop => ?_⟩
      · have e1 := decodeLList_length k2
        have e2 := ConLecheX86.Link.M3c.PropRdL.decNs_length g3
        show usL.length = cv.lps.length
        omega
      · rcases Nat.eq_zero_or_pos y.a.cs.length with h0 | h0
        · rw [h0] at hlbr
          rw [show lbrCut y.σ.store (⟨y.a.L, y.a.e, y.a.top, y.a.cs⟩ : LrA).t 0 = true from hz hlbr] at hop
          cases hop
        · exact h0
  refine ⟨⟨y.S, y.B, y.fe, y.x, y.σ, y.φ, y.e, y.lo, y.lim, ⟨y.a.L, y.a.e, y.a.top, y.a.cs⟩⟩, emp, ?_, ?_, hacc, ?_, fun _ hr => hr, fun _ _ he => he⟩
  · rw [sepConj_emp]; exact entails_refl _
  · refine ⟨⟨h14, h15, ⟨hdi, hsi, hdx, hcx, htop, hlive hde, fun v hv => ⟨hlive (hcs v hv).1, hz (hcs v hv).2⟩⟩, hrep, hφ, hφ', hlo, ?_⟩, hfit⟩
    exact Nat.le_trans (Nat.add_le_add_left hnd _) hneed
  · intro s
    rw [sepConj_emp]
    refine Entails.sepExists_elim fun v => Entails.sepExists_elim fun σ' => Entails.sepExists_elim fun x' => Entails.sepExists_elim fun φ' =>
      Entails.pure_left fun hp => ?_
    exact Entails.sepExists_right v (Entails.sepExists_right σ' (Entails.sepExists_right x' (Entails.sepExists_right φ' (pure_intro ⟨hp, trivial⟩))))

end ConLecheX86.F2.Compose.Bridge.LrKnot
