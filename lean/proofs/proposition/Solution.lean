-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S3.FiniteGroups.PowerInvariantRefinement

open D5.S3.FiniteGroups.PowerInvariantRefinement

theorem wishpool_solution : wishpool_target_prop := by
  let toUpstream : FernandesFiniteGroup → FG := fun G => ⟨G.carrier, G.group, G.finite⟩
  let fromUpstream : FG → FernandesFiniteGroup := fun G => ⟨G.carrier, G.group, G.finite⟩
  obtain ⟨hEquiv, ⟨hIso, G₁, H₁, hRelated₁, hNotIso₁⟩,
    ⟨hPower, G₂, H₂, hPower₂, hNotRelated₂⟩⟩ := finite_source_endpoint
  refine ⟨fun G H => R (toUpstream G) (toUpstream H), ?_, ?_, ?_⟩
  · constructor
    · intro G
      exact hEquiv.refl (toUpstream G)
    · intro G H h
      exact hEquiv.symm h
    · intro G H K h₁ h₂
      exact hEquiv.trans h₁ h₂
  · exact ⟨fun G H h => hIso (toUpstream G) (toUpstream H) h,
      fromUpstream G₁, fromUpstream H₁, hRelated₁, hNotIso₁⟩
  · exact ⟨fun G H h => hPower (toUpstream G) (toUpstream H) h,
      fromUpstream G₂, fromUpstream H₂, hPower₂, hNotRelated₂⟩
