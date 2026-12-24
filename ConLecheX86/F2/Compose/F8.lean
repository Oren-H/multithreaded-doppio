import ConLecheX86Text.Version37
import ConLecheX86.F2.Prove.Kept.ResWalkMeets
import ConLecheX86Text.F2
import ConLecheX86.F2.Compose.FieldsF8
import ConLecheX86.F2.Prove.Kept.PutClosed
import ConLecheX86.F2.Prove.Kept.KrFarDoors
import ConLecheX86.F2.Compose.Placed3.New
import ConLecheX86.F2.Prove.Kept.WcoreGet
import ConLecheX86.F2.Prove.Kept.WcorePutFull
import ConLecheX86.F2.Prove.Kept.LmGet
import ConLecheX86.F2.Prove.Kept.LmPut
import ConLecheX86.F2.Prove.Kept.RulePut
import ConLecheX86.Prove.Kept.PmGet
import ConLecheX86.F2.Prove.Kept.CtGet
import ConLecheX86.F2.Prove.Kept.CtTyPut
import ConLecheX86.F2.Prove.Kept.CtValPut
import ConLecheX86.F2.Prove.Kept.LeqvGet
import ConLecheX86.F2.Prove.Kept.LeqvPut
import ConLecheX86.F2.Prove.Kept.RuleGet
import ConLecheX86.F2.Prove.Walk.Wrap
import ConLecheX86.F2.Compose.Placed3.Part2
import ConLecheX86.F2.Compose.Placed3.Part3
import ConLecheX86.F2.Compose.Placed3.Part4
import ConLecheX86.F2.Prove.Kept.RulePutText
import ConLecheX86.F2.Prove.Kept.CtTyPutText
import ConLecheX86.F2.Prove.Kept.PmPutMeets
import ConLecheX86.F2.Prove.Kept.TypePutJText
import ConLecheX86.F2.Prove.Kept.FreshMeetsText
import ConLecheX86.F2.Prove.Kept.WcoreGetText
import ConLecheX86.F2.Prove.Kept.TypeGetText
import ConLecheX86.F2.Prove.Kept.CtValPutText
import ConLecheX86.F2.Prove.Kept.CtGetText
import ConLecheX86.F2.Prove.Kept.SecondXPutText
import ConLecheX86.F2.Prove.Kept.SecondXLookText
import ConLecheX86.F2.Prove.Kept.XGetMoreText
import ConLecheX86.F2.Prove.Kept.XGet

open Kraken.X64

namespace ConLecheX86.F2.Compose.F8

open Kraken.X64.Parser X86WP X86WP.Mech

variable [XHost]

theorem f8_res_walk {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version37.fn.res_walk k) :
    ConLecheX86.F2.Prove.Kept.Fresh.resWalkC.Meets 0 (Kraken.Labels.label! "res_walk") :=
  ConLecheX86.F2.Prove.Kept.Fresh.res_walk_meets hk (2 ^ 64)

end ConLecheX86.F2.Compose.F8

namespace ConLecheX86.F2.Compose.F8

open Kraken.X64.Parser X86WP X86WP.Mech
open ConLecheX86.Compose (HostOf)

variable [XHost]

section Build

/-- `lm_get`'s contract from its placement. -/
theorem f8_lm_get {code ro : Program} [HostOf code ro]
    (hlg : ConLecheX86.Text.F2.fn.lm_get <:+: code) :
    ConLecheX86.Prove.Kept.LmGet.lmGetC.Meets 0 (Kraken.Labels.label! "lm_get") := by
  obtain ⟨_, hg⟩ := HostOf.placed (ro := ro) hlg
  exact ConLecheX86.F2.Prove.Kept.LmGet.lm_get_meets_f2 hg

/-- The three doors of `kr_far` from its placement. -/
theorem f8_far_t1m {code ro : Program} [HostOf code ro] (hfa : ConLecheX86.Text.Version37.fn.kr_far <:+: code) :
    (ConLecheX86.F2.Prove.Kept.KrFarX.farC 1536#64 1544#64).Meets 56 (Kraken.Labels.label! "kr_far_t1m") := by
  obtain ⟨_, hg⟩ := HostOf.placed (ro := ro) hfa
  exact ConLecheX86.F2.Prove.Kept.KrFar.kr_far_t1m_meets hg

theorem f8_far_t2m {code ro : Program} [HostOf code ro] (hfa : ConLecheX86.Text.Version37.fn.kr_far <:+: code) :
    (ConLecheX86.F2.Prove.Kept.KrFarX.farC 1496#64 1504#64).Meets 56 (Kraken.Labels.label! "kr_far_t2m") := by
  obtain ⟨_, hg⟩ := HostOf.placed (ro := ro) hfa
  exact ConLecheX86.F2.Prove.Kept.KrFar.kr_far_t2m_meets hg

theorem f8_far_x {code ro : Program} [HostOf code ro] (hfa : ConLecheX86.Text.Version37.fn.kr_far <:+: code) :
    ConLecheX86.F2.Prove.Kept.KrFarX.farXC.Meets 56 (Kraken.Labels.label! "kr_far_x") := by
  obtain ⟨_, hg⟩ := HostOf.placed (ro := ro) hfa
  exact ConLecheX86.F2.Prove.Kept.KrFar.kr_far_x_meets hg

theorem f8_x2_look {code ro : Program} [HostOf code ro] (h2 : ConLecheX86.Text.Version37.fn.kr_x2 <:+: code) :
    ConLecheX86.F2.Prove.Kept.SecondX.x2LookC.Meets 0 (Kraken.Labels.label! "kr_x2_look") := by
  obtain ⟨_, hk⟩ := HostOf.placed (ro := ro) h2
  exact ConLecheX86.F2.Prove.Kept.SecondX.kr_x2_look_meets hk

theorem f8_x2_put {code ro : Program} [HostOf code ro] (h2 : ConLecheX86.Text.Version37.fn.kr_x2 <:+: code) :
    ConLecheX86.F2.Prove.Kept.SecondX.x2PutC.Meets 0 (Kraken.Labels.label! "kr_x2_put") := by
  obtain ⟨_, hk⟩ := HostOf.placed (ro := ro) h2
  exact ConLecheX86.F2.Prove.Kept.SecondX.kr_x2_put_meets hk

theorem f8_x_get_more {code ro : Program} [HostOf code ro] (hlg : ConLecheX86.Text.F2.fn.lm_get <:+: code) (h2 : ConLecheX86.Text.Version37.fn.kr_x2 <:+: code) :
    ConLecheX86.Prove.Kept.XGet.xMoreC.Meets 72 (Kraken.Labels.label! "kr_x_get_more") := by
  obtain ⟨_, hk⟩ := HostOf.placed (ro := ro) h2
  exact ConLecheX86.F2.Prove.Kept.XGet.kr_x_get_more_meets hk (f8_lm_get (ro := ro) hlg) (f8_x2_look (ro := ro) h2)

theorem f8_kr_x_get {code ro : Program} [HostOf code ro]
    (hlg : ConLecheX86.Text.F2.fn.lm_get <:+: code)
    (hfa : ConLecheX86.Text.Version37.fn.kr_far <:+: code) (h2 : ConLecheX86.Text.Version37.fn.kr_x2 <:+: code) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version37.fn.kr_x_get k) :
    ConLecheX86.Prove.Kept.XGet.xGetC.Meets 72 (Kraken.Labels.label! "kr_x_get") :=
  ConLecheX86.F2.Prove.Kept.XGet.kr_x_get_meets_f2 hk (f8_far_x (ro := ro) hfa) (f8_x_get_more (ro := ro) hlg h2)

/-- `lm_put`'s contract from its placement, raised to the reservation 48 its callers ask. -/
theorem f8_lm_put {code ro : Program} [HostOf code ro]
    (hlp : ConLecheX86.Text.F2.fn.lm_put <:+: code) :
    ConLecheX86.Prove.Kept.LmPut.lmPutC.Meets 48 (Kraken.Labels.label! "lm_put") := by
  obtain ⟨_, hg⟩ := HostOf.placed (ro := ro) hlp
  exact X86WP.Mech.Contract.Meets.mono_room (ConLecheX86.F2.Prove.Kept.LmPut.lm_put_meets_f2 hg)
    (Nat.zero_le _) (by omega)

/-- `kr_type_get`'s field, at `kr_x_get`'s and `lm_get`'s placements. -/
theorem f8_kr_type_get {code ro : Program} [HostOf code ro]
    (hxg : ConLecheX86.Text.Version37.fn.kr_x_get <:+: code)
    (hlg : ConLecheX86.Text.F2.fn.lm_get <:+: code)
    (hfa : ConLecheX86.Text.Version37.fn.kr_far <:+: code) (h2 : ConLecheX86.Text.Version37.fn.kr_x2 <:+: code) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version37.fn.kr_type_get k) :
    ConLecheX86.F2.Prove.Kept.TypeGet.typeGetC.Meets 72 (Kraken.Labels.label! "kr_type_get") := by
  obtain ⟨_, hg⟩ := HostOf.placed (ro := ro) hxg
  exact ConLecheX86.F2.Prove.Kept.TypeGet.kr_type_get_meets_f2 hk (f8_kr_x_get (ro := ro) hlg hfa h2 hg)
    (f8_lm_get (ro := ro) hlg) (f8_far_t1m (ro := ro) hfa)

/-- `kr_fresh`'s field, at `res_walk`'s placement. -/
theorem f8_kr_fresh {code ro : Program} [HostOf code ro]
    (hrw : ConLecheX86.Text.Version37.fn.res_walk <:+: code) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version37.fn.kr_fresh k) :
    ConLecheX86.F2.Prove.Kept.Fresh.freshC.Meets 16 (Kraken.Labels.label! "kr_fresh") := by
  obtain ⟨_, hg⟩ := HostOf.placed (ro := ro) hrw
  exact ConLecheX86.F2.Prove.Kept.Fresh.kr_fresh_meets_f2 hk (f8_res_walk hg)

/-- `kr_x_put`'s field, at `res_walk`'s, `kr_fresh`'s and `lm_put`'s placements. -/
theorem f8_kr_x_put {code ro : Program} [HostOf code ro]
    (hrw : ConLecheX86.Text.Version37.fn.res_walk <:+: code)
    (hkf : ConLecheX86.Text.Version37.fn.kr_fresh <:+: code)
    (hlp : ConLecheX86.Text.F2.fn.lm_put <:+: code)
    (hfa : ConLecheX86.Text.Version37.fn.kr_far <:+: code) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version37.fn.kr_x_put k) :
    ConLecheX86.F2.Prove.Kept.XPut.xPutC.Meets 72 (Kraken.Labels.label! "kr_x_put") := by
  obtain ⟨_, hg⟩ := HostOf.placed (ro := ro) hkf
  exact ConLecheX86.F2.Prove.Kept.XPut.kr_x_put_meets_f2 hk (f8_far_x (ro := ro) hfa) (f8_kr_fresh (ro := ro) hrw hg)
    (f8_lm_put (ro := ro) hlp)

/-- `kr_type_put`'s field (the joined contract), at four placements. -/
theorem f8_kr_type_put {code ro : Program} [HostOf code ro]
    (hrw : ConLecheX86.Text.Version37.fn.res_walk <:+: code)
    (hkf : ConLecheX86.Text.Version37.fn.kr_fresh <:+: code)
    (hxp : ConLecheX86.Text.Version37.fn.kr_x_put <:+: code)
    (hlp : ConLecheX86.Text.F2.fn.lm_put <:+: code)
    (hfa : ConLecheX86.Text.Version37.fn.kr_far <:+: code) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version37.fn.kr_type_put k) :
    ConLecheX86.F2.Prove.Kept.TypePut.typePutCJ.Meets 72 (Kraken.Labels.label! "kr_type_put") := by
  obtain ⟨_, hf⟩ := HostOf.placed (ro := ro) hkf
  obtain ⟨_, hx⟩ := HostOf.placed (ro := ro) hxp
  exact ConLecheX86.F2.Prove.Kept.TypePutJ.kr_type_put_meets_j hk (f8_far_t1m (ro := ro) hfa) (f8_kr_fresh (ro := ro) hrw hf)
    (f8_kr_x_put (ro := ro) hrw hkf hlp hfa hx) (f8_lm_put (ro := ro) hlp)

/-- `kr_ctty_put`'s field, at `res_walk`'s and `kr_fresh`'s placements. -/
theorem f8_kr_ctty_put {code ro : Program} [HostOf code ro]
    (hrw : ConLecheX86.Text.Version37.fn.res_walk <:+: code)
    (hkf : ConLecheX86.Text.Version37.fn.kr_fresh <:+: code) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.kr_ctty_put k) :
    (ConLecheX86.F2.Prove.Kept.CtPut.ctPutC 0).Meets 48 (Kraken.Labels.label! "kr_ctty_put") := by
  obtain ⟨_, hg⟩ := HostOf.placed (ro := ro) hkf
  exact ConLecheX86.F2.Prove.Kept.CtPut.kr_ctty_put_meets_f2_of hk (f8_kr_fresh (ro := ro) hrw hg)

/-- `kr_ctval_put`'s field, at `res_walk`'s and `kr_fresh`'s placements. -/
theorem f8_kr_ctval_put {code ro : Program} [HostOf code ro]
    (hrw : ConLecheX86.Text.Version37.fn.res_walk <:+: code)
    (hkf : ConLecheX86.Text.Version37.fn.kr_fresh <:+: code) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.kr_ctval_put k) :
    (ConLecheX86.F2.Prove.Kept.CtPut.ctPutC 4).Meets 48 (Kraken.Labels.label! "kr_ctval_put") := by
  obtain ⟨_, hg⟩ := HostOf.placed (ro := ro) hkf
  exact ConLecheX86.F2.Prove.Kept.CtPut.kr_ctval_put_meets_f2_of hk (f8_kr_fresh (ro := ro) hrw hg)

theorem f8_kr_wcore_get {code ro : Program} [HostOf code ro]
    (hxg : ConLecheX86.Text.Version37.fn.kr_x_get <:+: code)
    (hlg : ConLecheX86.Text.F2.fn.lm_get <:+: code)
    (hfa : ConLecheX86.Text.Version37.fn.kr_far <:+: code) (h2 : ConLecheX86.Text.Version37.fn.kr_x2 <:+: code) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version37.fn.kr_wcore_get k) :
    ConLecheX86.F2.Prove.Kept.WcoreGet.wcoreGetC.Meets 88 (Kraken.Labels.label! "kr_wcore_get") := by
  obtain ⟨_, hg⟩ := HostOf.placed (ro := ro) hxg
  exact ConLecheX86.F2.Prove.Kept.WcoreGet.kr_wcore_get_meets_f2 hk (f8_kr_x_get (ro := ro) hlg hfa h2 hg)
    (f8_lm_get (ro := ro) hlg) (f8_far_t2m (ro := ro) hfa)

/-- `kr_wcore_put`'s field, at four placements. -/
theorem f8_kr_wcore_put {code ro : Program} [HostOf code ro]
    (hrw : ConLecheX86.Text.Version37.fn.res_walk <:+: code)
    (hkf : ConLecheX86.Text.Version37.fn.kr_fresh <:+: code)
    (hxp : ConLecheX86.Text.Version37.fn.kr_x_put <:+: code)
    (hlp : ConLecheX86.Text.F2.fn.lm_put <:+: code)
    (hfa : ConLecheX86.Text.Version37.fn.kr_far <:+: code) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version37.fn.kr_wcore_put k) :
    ConLecheX86.F2.Prove.Kept.WcorePut.wcorePutC.Meets 72 (Kraken.Labels.label! "kr_wcore_put") := by
  obtain ⟨_, hf⟩ := HostOf.placed (ro := ro) hkf
  obtain ⟨_, hx⟩ := HostOf.placed (ro := ro) hxp
  exact ConLecheX86.F2.Prove.Kept.WcorePut.kr_wcore_put_meets hk (f8_kr_fresh (ro := ro) hrw hf)
    (f8_kr_x_put (ro := ro) hrw hkf hlp hfa hx) (f8_lm_put (ro := ro) hlp) (f8_far_t2m (ro := ro) hfa)

end Build

omit [XHost] in
theorem allF8_in {code ro : Program} (V : ConLecheX86.F2.Compose.Views)
    (hrw : ConLecheX86.Text.Version37.fn.res_walk <:+: code) (hkf : ConLecheX86.Text.Version37.fn.kr_fresh <:+: code)
    (hxg : ConLecheX86.Text.Version37.fn.kr_x_get <:+: code) (hxp : ConLecheX86.Text.Version37.fn.kr_x_put <:+: code)
    (hlg : ConLecheX86.Text.F2.fn.lm_get <:+: code)
    (hlp : ConLecheX86.Text.F2.fn.lm_put <:+: code) (hfa : ConLecheX86.Text.Version37.fn.kr_far <:+: code)
    (h2 : ConLecheX86.Text.Version37.fn.kr_x2 <:+: code) :
    ConLecheX86.F2.Compose.AllF8 code ro V where
  kr_fresh := f8_kr_fresh (ro := ro) hrw
  res_walk := f8_res_walk
  kr_type_get := f8_kr_type_get (ro := ro) hxg hlg hfa h2
  kr_type_put := f8_kr_type_put (ro := ro) hrw hkf hxp hlp hfa
  kr_x_get := f8_kr_x_get (ro := ro) hlg hfa h2
  kr_x_put := f8_kr_x_put (ro := ro) hrw hkf hlp hfa
  kr_wcore_get := f8_kr_wcore_get (ro := ro) hxg hlg hfa h2
  kr_wcore_put := f8_kr_wcore_put (ro := ro) hrw hkf hxp hlp hfa
  lm_get := fun hk => ConLecheX86.F2.Prove.Kept.LmGet.lm_get_meets_f2 hk
  lm_put := fun hk => ConLecheX86.F2.Prove.Kept.LmPut.lm_put_meets_f2 hk
  kr_ctty_get := fun hk => ConLecheX86.F2.Prove.Kept.kr_ctty_get_meets_f2 hk
  kr_ctval_get := fun hk => ConLecheX86.F2.Prove.Kept.kr_ctval_get_meets_f2 hk
  kr_ctty_put := f8_kr_ctty_put (ro := ro) hrw hkf
  kr_ctval_put := f8_kr_ctval_put (ro := ro) hrw hkf
  leqv_get := fun hk => ConLecheX86.F2.Prove.Kept.LeqvGet.leqv_get_meets_f2 hk
  leqv_put := fun hk => ConLecheX86.F2.Prove.Kept.LeqvPut.leqv_put_meets_f2 hk
  rule_get := fun hk hk2 => ConLecheX86.F2.Prove.Kept.RuleGet.rule_get_meets_f2 hk hk2
  rule_put := fun hk hk2 => ConLecheX86.F2.Prove.Kept.rule_put_meets_f2 hk hk2
  walk_wrap := fun hk => ConLecheX86.F2.Prove.Walk.Wrap.walk_wrap_meets_fn hk

omit [XHost] in
theorem res_walk_in3 : ConLecheX86.Text.Version37.fn.res_walk <:+: ConLecheX86.Text.Version37.code :=
  ConLecheX86.F2.Compose.Placed3.inf3_res_walk

omit [XHost] in
theorem kr_fresh_in3 : ConLecheX86.Text.Version37.fn.kr_fresh <:+: ConLecheX86.Text.Version37.code :=
  ConLecheX86.F2.Compose.Placed3.inf3_kr_fresh

omit [XHost] in
theorem kr_x_get_in3 : ConLecheX86.Text.Version37.fn.kr_x_get <:+: ConLecheX86.Text.Version37.code :=
  ConLecheX86.F2.Compose.Placed3.inf3_kr_x_get

omit [XHost] in
theorem kr_x_put_in3 : ConLecheX86.Text.Version37.fn.kr_x_put <:+: ConLecheX86.Text.Version37.code :=
  ConLecheX86.F2.Compose.Placed3.inf3_kr_x_put

omit [XHost] in
theorem lm_get_in3 : ConLecheX86.Text.F2.fn.lm_get <:+: ConLecheX86.Text.Version37.code :=
  ConLecheX86.F2.Compose.Placed3.inf3_lm_get

omit [XHost] in
theorem lm_put_in3 : ConLecheX86.Text.F2.fn.lm_put <:+: ConLecheX86.Text.Version37.code :=
  ConLecheX86.F2.Compose.Placed3.inf3_lm_put

omit [XHost] in
theorem kr_far_in3 : ConLecheX86.Text.Version37.fn.kr_far <:+: ConLecheX86.Text.Version37.code :=
  ConLecheX86.F2.Compose.Placed3.inf3_kr_far

omit [XHost] in
theorem kr_x2_in3 : ConLecheX86.Text.Version37.fn.kr_x2 <:+: ConLecheX86.Text.Version37.code :=
  ConLecheX86.F2.Compose.Placed3.inf3_kr_x2

theorem xGetMore_c3 [HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata] : ConLecheX86.Prove.Kept.XGet.xMoreC.Meets 72 (Kraken.Labels.label! "kr_x_get_more") :=
  f8_x_get_more (ro := ConLecheX86.Text.Version37.rodata) lm_get_in3 kr_x2_in3

theorem x2Put_c3 [HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata] : ConLecheX86.F2.Prove.Kept.SecondX.x2PutC.Meets 0 (Kraken.Labels.label! "kr_x2_put") :=
  f8_x2_put (ro := ConLecheX86.Text.Version37.rodata) kr_x2_in3

omit [XHost] in
theorem allF8_of3 {ro : Program} (V : ConLecheX86.F2.Compose.Views) :
    ConLecheX86.F2.Compose.AllF8 ConLecheX86.Text.Version37.code ro V :=
  allF8_in V res_walk_in3 kr_fresh_in3 kr_x_get_in3 kr_x_put_in3 lm_get_in3 lm_put_in3 kr_far_in3 kr_x2_in3

end ConLecheX86.F2.Compose.F8
