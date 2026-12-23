import ConLecheX86.Prove.F9.ClCheckCapTierLawSm
import ConLecheX86.Prove.F9.FlushInstW
import ConLecheX86.M2.ResOK
import ConLecheX86.M1.LinkRestrict
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.GateKeep
import ConLecheX86.Prove.Env.Laid
import ConLecheX86.F2.Prove.Env.Push
import ConLecheX86.F2.Prove.Env.PushLemmas
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.Prove.F9.ClCheckCapRetopGaps

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store
open ConLecheX86.Prove.F9.IfaceWhole (St fvW)
open ConLecheX86.Prove.F7

namespace ConLecheX86.F2.Prove.F9.ClCheckCap
open_if_ns ConLecheX86.Prove.F9.ClCheckCap
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.ClCheckCap

/-! ## 0. The state's view -/

/-! ## 1. The identity renaming -/

/-! ## 2. Stores with the same nodes, numbers and decodes -/

/-- A 64-bit load at unit `j` of two unit lists that agree at units `j` and `j + 1`. -/
theorem u64At_agree {us us' : List (BitVec 32)} {j : Nat} (h0 : us'.getD j 0 = us.getD j 0)
    (h1 : us'.getD (j + 1) 0 = us.getD (j + 1) 0) :
    ConLecheX86.Prove.Store.u64At us' j = ConLecheX86.Prove.Store.u64At us j := by
  unfold ConLecheX86.Prove.Store.u64At; rw [h0, h1]

section Congr
variable {st st' : Store}

/-- **`EnvRep` at a store with the same nodes and declaration numbers**, and an image with the same name words. -/
theorem envRep_congr {V : EnvV} {img img' : ConLecheX86.Prove.Store.StoreImg2} {e : ConLecheX86.Prove.Env.EnvImg}
    (hr : ConLecheX86.F2.Prove.Env.EnvRep st V img e) (hn : ∀ h, st'.node? h = st.node? h)
    (hd : ∀ n, st'.declOf n = st.declOf n)
    (hnw : ∀ (h : Handle) (v : NodeN), st.node? h = some (.n v) →
      ConLecheX86.F2.Prove.Env.nw img'.us h = ConLecheX86.F2.Prove.Env.nw img.us h) :
    ConLecheX86.F2.Prove.Env.EnvRep st' V img' e :=
  { hr with
    word := fun h v hv => by
      rw [hn] at hv
      rw [hd, hnw h v hv]
      exact hr.word h v hv
    decl_name := fun h hne => by
      rw [hd] at hne
      rw [hn]
      exact hr.decl_name h hne
    own_decl := fun k c hk => by
      rw [hd]
      exact hr.own_decl k c hk
    name := fun h v k c hv hdk hk => by
      rw [hn] at hv
      rw [hd] at hdk
      exact hr.name h v k c hv hdk hk
    own := fun k c o hk ho => by
      obtain ⟨v, hv⟩ := hr.decl_name c.cv.name (by rw [hr.own_decl k c hk]; omega)
      rw [hnw _ v hv]
      exact hr.own k c o hk ho
    fresh := fun j hj => by
      obtain ⟨a, b, v, hv⟩ := hr.fresh j hj
      exact ⟨a, by rw [hnw _ v hv]; exact b, v, by rw [hn]; exact hv⟩ }

/-- **The environment part (`EnvOKW`, all fourteen facts) at a store with the same nodes, declaration numbers and
decodes**, and an image with the same word 2 (units `n + 4`, `n + 5`) at every name node. -/
theorem envOKW_congr {fe : EnvV} {img img' : ConLecheX86.Prove.Store.StoreImg2} {e : ConLecheX86.Prove.Env.EnvImg}
    (h : ConLecheX86.F2.Prove.F7.EnvOKW fe st img e) (hn : ∀ h, st'.node? h = st.node? h)
    (hd : ∀ n, st'.declOf n = st.declOf n)
    (hE : ∀ h, st'.decodeE h = st.decodeE h) (hN : ∀ h, st'.decodeN h = st.decodeN h)
    (hL : ∀ h, st'.decodeL h = st.decodeL h) (hLs : ∀ h, st'.decodeLs h = st.decodeLs h)
    (hws : ∀ (n : Handle) (v : NodeN), st.node? n = some (.n v) →
      ConLecheX86.Prove.Store.u64At img'.us (n + 4) = ConLecheX86.Prove.Store.u64At img.us (n + 4)) :
    ConLecheX86.F2.Prove.F7.EnvOKW fe st' img' e where
  rep := envRep_congr h.rep hn hd (fun n v hv => by unfold ConLecheX86.F2.Prove.Env.nw; rw [hws n v hv])
  names := fun n c hf => cNames_congr hn (h.names n c (by rwa [findV_congr hd] at hf))
  types := fun n c hf => by rw [hE]; exact h.types n c (by rwa [findV_congr hd] at hf)
  tctors := fun T tb hf => isNameN_congr hn (h.tctors T tb (by rwa [findTableV_congr hd] at hf))
  lives := fun n c hf => constLive_congr hn hE hL (h.lives n c (by rwa [findV_congr hd] at hf))
  tbodies := fun T tb hf b hb => by
    rw [hE]
    exact h.tbodies T tb (by rwa [findTableV_congr hd] at hf) b hb
  decs := fun n c hf => constDecs_congr hE hN (h.decs n c (by rwa [findV_congr hd] at hf))
  flags := fun n v hv => by
    rw [hn] at hv
    rw [hws n v hv]
    exact h.flags n v hv
  wkN := fun k => isNameN_congr hn (h.wkN k)
  envDec := envDec_congr (decKept_congr hE hN hL hLs _) h.envDec
  decls := fun g hg => by
    rw [hN] at hg
    obtain ⟨v, hv⟩ := isNameN_of_decodeN' hg
    rw [hws g v hv, hd]
    exact h.decls g hg
  flagsX := fun c v hv op => by
    rw [hn] at hv
    rw [hws c v hv]
    exact h.flagsX c v hv op
  ovlDec := ovlDec_congr (decKept_congr hE hN hL hLs _) h.ovlDec

end Congr

/-! ## 3-5. The retop's store facts -/

/-! ## 6. The environment part at the retopped store -/

/-- **`EnvRep` at the retopped store and an image whose units agree below the old top.** -/
theorem envRep_retop {st : Store} {V : EnvV} {img img' : ConLecheX86.Prove.Store.StoreImg2}
    {e : ConLecheX86.Prove.Env.EnvImg}
    (hr : ConLecheX86.F2.Prove.Env.EnvRep st V img e) (hwf : st.WF2) (t c : Nat)
    (hag : ∀ (j : Nat) (d : BitVec 32), j < st.top → img'.us.getD j d = img.us.getD j d) :
    ConLecheX86.F2.Prove.Env.EnvRep (st.restrict (fun h => decide (h < st.top)) t c) V img' e := by
  have hdl : ∀ n, st.declOf n ≠ 0 → n < st.top := fun n hn' => by
    obtain ⟨v, hv⟩ := hr.decl_name n hn'
    exact Nat.lt_of_le_of_lt (Nat.le_add_right n 5) (ConLecheX86.F2.Prove.Env.name_word_lt_top2 hwf hv)
  exact envRep_congr hr (ConLecheX86.Link.retop_node? hwf.toWF t c) (retop_declOf hdl t c)
    (fun h v hv => by
      have h5 := ConLecheX86.F2.Prove.Env.name_word_lt_top2 hwf hv
      unfold ConLecheX86.F2.Prove.Env.nw
      rw [u64At_agree (hag _ _ (Nat.lt_of_succ_lt h5)) (hag _ _ h5)])

/-- **The environment part (`EnvOKW`) at the retopped store and an image whose units agree below the old top.** -/
theorem envOKW_retop {fe : EnvV} {st : Store} {img img' : ConLecheX86.Prove.Store.StoreImg2}
    {e : ConLecheX86.Prove.Env.EnvImg}
    (h : ConLecheX86.F2.Prove.F7.EnvOKW fe st img e) (hwf : st.WF2) (t c : Nat)
    (hag : ∀ (j : Nat) (d : BitVec 32), j < st.top → img'.us.getD j d = img.us.getD j d) :
    ConLecheX86.F2.Prove.F7.EnvOKW fe (st.restrict (fun h => decide (h < st.top)) t c) img' e := by
  have hdl : ∀ n, st.declOf n ≠ 0 → n < st.top := fun n hn' => by
    obtain ⟨v, hv⟩ := h.rep.decl_name n hn'
    exact Nat.lt_of_le_of_lt (Nat.le_add_right n 5) (ConLecheX86.F2.Prove.Env.name_word_lt_top2 hwf hv)
  exact envOKW_congr h (ConLecheX86.Link.retop_node? hwf.toWF t c) (retop_declOf hdl t c)
    (ConLecheX86.Link.retop_decodeE hwf.toWF t c) (ConLecheX86.Link.retop_decodeN hwf.toWF t c)
    (ConLecheX86.Link.retop_decodeL hwf.toWF t c) (ConLecheX86.Link.retop_decodeLs hwf.toWF t c)
    (fun n v hv => u64At_agree (hag _ _ (Nat.lt_of_succ_lt (ConLecheX86.F2.Prove.Env.name_word_lt_top2 hwf hv)))
      (hag _ _ (ConLecheX86.F2.Prove.Env.name_word_lt_top2 hwf hv)))

end ConLecheX86.F2.Prove.F9.ClCheckCap
