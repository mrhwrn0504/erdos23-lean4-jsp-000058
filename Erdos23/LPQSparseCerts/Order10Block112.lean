module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert2688 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7490,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (2, 6), (2, 8), (3, 7), (3, 9), (4, 9)],
  demands := [(0, 1), (0, 3), (0, 4), (1, 4), (2, 3), (2, 4), (5, 6), (5, 7), (5, 9), (6, 9), (7, 8), (8, 9)],
  weights := [25, 49, 81, 25, 25, 49, 25, 49, 81, 25, 25, 49],
  dualCuts := [(332, ((25 : ℚ) / (1 : ℚ))), (365, ((56 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((81 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2688_valid : lpqSparseCertificateCheck lpqOrder10Cert2688 = true := by
  decide +kernel

def lpqOrder10Cert2689 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7491,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9)],
  demands := [(0, 1), (0, 4), (1, 4), (3, 4), (5, 6), (5, 7), (5, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(264, ((25 : ℚ) / (1 : ℚ))), (495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2689_valid : lpqSparseCertificateCheck lpqOrder10Cert2689 = true := by
  decide +kernel

def lpqOrder10Cert2690 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7493,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9)],
  demands := [(0, 4), (1, 4), (3, 4), (5, 6), (5, 7), (5, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(264, ((25 : ℚ) / (1 : ℚ))), (495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2690_valid : lpqSparseCertificateCheck lpqOrder10Cert2690 = true := by
  decide +kernel

def lpqOrder10Cert2691 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7495,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (2, 6), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 1), (0, 3), (1, 4), (2, 3), (5, 6), (5, 7), (5, 9), (6, 9), (7, 8)],
  weights := [25, 25, 25, 25, 25, 49, 25, 25, 25],
  dualCuts := [(99, ((1 : ℚ) / (1 : ℚ))), (325, ((24 : ℚ) / (1 : ℚ))), (495, ((24 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2691_valid : lpqSparseCertificateCheck lpqOrder10Cert2691 = true := by
  decide +kernel

def lpqOrder10Cert2692 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7497,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 3), (2, 3), (5, 6), (5, 7), (5, 9), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(34, ((25 : ℚ) / (2 : ℚ))), (324, ((25 : ℚ) / (2 : ℚ))), (495, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert2692_valid : lpqSparseCertificateCheck lpqOrder10Cert2692 = true := by
  decide +kernel

def lpqOrder10Cert2693 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7499,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9)],
  demands := [(5, 6), (5, 7), (5, 9), (7, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2693_valid : lpqSparseCertificateCheck lpqOrder10Cert2693 = true := by
  decide +kernel

def lpqOrder10Cert2694 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7506,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (2, 7), (2, 8), (3, 7), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 3), (1, 2), (1, 3), (1, 4), (1, 5), (2, 5), (3, 4), (3, 5), (6, 7), (7, 9)],
  weights := [25, 25, 49, 25, 25, 25, 25, 49, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ))), (70, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2694_valid : lpqSparseCertificateCheck lpqOrder10Cert2694 = true := by
  decide +kernel

def lpqOrder10Cert2695 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7509,
  edges := [(0, 6), (0, 8), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (5, 9)],
  demands := [(0, 3), (0, 5), (1, 3), (1, 4), (3, 4), (3, 5), (4, 5), (6, 7)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(68, ((25 : ℚ) / (2 : ℚ))), (305, ((25 : ℚ) / (2 : ℚ))), (375, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert2695_valid : lpqSparseCertificateCheck lpqOrder10Cert2695 = true := by
  decide +kernel

def lpqOrder10Cert2696 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7511,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (2, 6), (2, 9), (3, 7), (4, 9), (6, 8), (7, 8), (8, 9)],
  demands := [(1, 4), (1, 5), (2, 3), (2, 5), (3, 4), (3, 5), (4, 5)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (2 : ℚ))), (69, ((25 : ℚ) / (2 : ℚ))), (266, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert2696_valid : lpqSparseCertificateCheck lpqOrder10Cert2696 = true := by
  decide +kernel

def lpqOrder10Cert2697 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7512,
  edges := [(0, 5), (0, 7), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9)],
  demands := [(0, 1), (1, 4), (3, 4), (5, 6), (5, 8), (6, 7), (6, 9)],
  weights := [25, 25, 25, 49, 25, 25, 25],
  dualCuts := [(165, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2697_valid : lpqSparseCertificateCheck lpqOrder10Cert2697 = true := by
  decide +kernel

def lpqOrder10Cert2698 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7513,
  edges := [(0, 5), (0, 6), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9)],
  demands := [(0, 3), (1, 4), (3, 4), (5, 7), (5, 8), (6, 7)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(199, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2698_valid : lpqSparseCertificateCheck lpqOrder10Cert2698 = true := by
  decide +kernel

def lpqOrder10Cert2699 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7514,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9)],
  demands := [(0, 1), (1, 4), (3, 4), (5, 6), (5, 7), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(101, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2699_valid : lpqSparseCertificateCheck lpqOrder10Cert2699 = true := by
  decide +kernel

def lpqOrder10Cert2700 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7515,
  edges := [(0, 5), (0, 6), (0, 9), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9)],
  demands := [(0, 3), (1, 2), (1, 3), (1, 4), (5, 7), (5, 8), (6, 7), (6, 8)],
  weights := [25, 25, 49, 25, 25, 25, 25, 25],
  dualCuts := [(462, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2700_valid : lpqSparseCertificateCheck lpqOrder10Cert2700 = true := by
  decide +kernel

def lpqOrder10Cert2701 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7516,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9)],
  demands := [(1, 4), (3, 4), (5, 6), (5, 7), (7, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(231, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2701_valid : lpqSparseCertificateCheck lpqOrder10Cert2701 = true := by
  decide +kernel

def lpqOrder10Cert2702 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7517,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9)],
  demands := [(0, 1), (0, 4), (3, 4), (5, 6), (5, 7), (5, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2702_valid : lpqSparseCertificateCheck lpqOrder10Cert2702 = true := by
  decide +kernel

def lpqOrder10Cert2703 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7518,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9)],
  demands := [(0, 1), (0, 3), (2, 3), (3, 4), (5, 6), (5, 7), (5, 9), (7, 8)],
  weights := [25, 49, 25, 25, 25, 49, 25, 25],
  dualCuts := [(68, ((25 : ℚ) / (1 : ℚ))), (495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2703_valid : lpqSparseCertificateCheck lpqOrder10Cert2703 = true := by
  decide +kernel

def lpqOrder10Cert2704 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7519,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9)],
  demands := [(0, 3), (2, 3), (3, 4), (5, 6), (5, 7), (7, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(68, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2704_valid : lpqSparseCertificateCheck lpqOrder10Cert2704 = true := by
  decide +kernel

def lpqOrder10Cert2705 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7520,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9)],
  demands := [(2, 3), (5, 6), (5, 7), (7, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(99, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2705_valid : lpqSparseCertificateCheck lpqOrder10Cert2705 = true := by
  decide +kernel

def lpqOrder10Cert2706 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7521,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (2, 6), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 1), (1, 4), (5, 6), (5, 7), (7, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(97, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2706_valid : lpqSparseCertificateCheck lpqOrder10Cert2706 = true := by
  decide +kernel

def lpqOrder10Cert2707 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7522,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 1), (0, 3), (5, 6), (5, 7), (5, 9), (7, 8)],
  weights := [25, 25, 25, 49, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((24 : ℚ) / (1 : ℚ))), (5, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2707_valid : lpqSparseCertificateCheck lpqOrder10Cert2707 = true := by
  decide +kernel

def lpqOrder10Cert2708 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7523,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 6), (5, 7), (7, 8)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2708_valid : lpqSparseCertificateCheck lpqOrder10Cert2708 = true := by
  decide +kernel

def lpqOrder10Cert2709 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7548,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (5, 9)],
  demands := [(0, 4), (1, 3), (1, 5), (2, 5), (3, 4), (4, 5), (8, 9)],
  weights := [25, 25, 25, 25, 25, 49, 25],
  dualCuts := [(139, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(5, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2709_valid : lpqSparseCertificateCheck lpqOrder10Cert2709 = true := by
  decide +kernel

def lpqOrder10Cert2710 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7551,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 6), (5, 7)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2710_valid : lpqSparseCertificateCheck lpqOrder10Cert2710 = true := by
  decide +kernel

def lpqOrder10Cert2711 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7552,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 6), (5, 7)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2711_valid : lpqSparseCertificateCheck lpqOrder10Cert2711 = true := by
  decide +kernel

end Erdos23
