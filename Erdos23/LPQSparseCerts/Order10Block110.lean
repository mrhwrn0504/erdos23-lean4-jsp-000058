module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert2640 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7321,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (2, 7), (2, 9), (3, 7), (3, 9), (4, 8), (5, 8)],
  demands := [(0, 4), (0, 5), (1, 2), (1, 3), (2, 4), (2, 5), (3, 4), (3, 5), (7, 8), (8, 9)],
  weights := [25, 25, 25, 25, 49, 49, 49, 49, 25, 25],
  dualCuts := [(153, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2640_valid : lpqSparseCertificateCheck lpqOrder10Cert2640 = true := by
  decide +kernel

def lpqOrder10Cert2641 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7326,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 9), (3, 7), (3, 9), (4, 8), (5, 8)],
  demands := [(1, 2), (1, 3), (2, 4), (2, 5), (3, 4), (3, 5)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(153, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2641_valid : lpqSparseCertificateCheck lpqOrder10Cert2641 = true := by
  decide +kernel

def lpqOrder10Cert2642 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7327,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 6), (5, 7)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2642_valid : lpqSparseCertificateCheck lpqOrder10Cert2642 = true := by
  decide +kernel

def lpqOrder10Cert2643 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7328,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 6), (5, 7)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2643_valid : lpqSparseCertificateCheck lpqOrder10Cert2643 = true := by
  decide +kernel

def lpqOrder10Cert2644 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7337,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 2), (2, 3), (2, 4), (5, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(66, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2644_valid : lpqSparseCertificateCheck lpqOrder10Cert2644 = true := by
  decide +kernel

def lpqOrder10Cert2645 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7339,
  edges := [(0, 5), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 6), (5, 7), (5, 8)],
  weights := [25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2645_valid : lpqSparseCertificateCheck lpqOrder10Cert2645 = true := by
  decide +kernel

def lpqOrder10Cert2646 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7344,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 6), (5, 7)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2646_valid : lpqSparseCertificateCheck lpqOrder10Cert2646 = true := by
  decide +kernel

def lpqOrder10Cert2647 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7349,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9)],
  demands := [(3, 4), (5, 6)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2647_valid : lpqSparseCertificateCheck lpqOrder10Cert2647 = true := by
  decide +kernel

def lpqOrder10Cert2648 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7350,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9)],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2648_valid : lpqSparseCertificateCheck lpqOrder10Cert2648 = true := by
  decide +kernel

def lpqOrder10Cert2649 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7355,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2649_valid : lpqSparseCertificateCheck lpqOrder10Cert2649 = true := by
  decide +kernel

def lpqOrder10Cert2650 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7358,
  edges := [(0, 5), (0, 7), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 6), (5, 8)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2650_valid : lpqSparseCertificateCheck lpqOrder10Cert2650 = true := by
  decide +kernel

def lpqOrder10Cert2651 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7362,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2651_valid : lpqSparseCertificateCheck lpqOrder10Cert2651 = true := by
  decide +kernel

def lpqOrder10Cert2652 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7402,
  edges := [(0, 5), (0, 7), (1, 6), (1, 7), (2, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (6, 8), (6, 9), (7, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2652_valid : lpqSparseCertificateCheck lpqOrder10Cert2652 = true := by
  decide +kernel

def lpqOrder10Cert2653 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7403,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 8)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2653_valid : lpqSparseCertificateCheck lpqOrder10Cert2653 = true := by
  decide +kernel

def lpqOrder10Cert2654 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7404,
  edges := [(0, 5), (0, 7), (1, 6), (1, 7), (2, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9), (7, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2654_valid : lpqSparseCertificateCheck lpqOrder10Cert2654 = true := by
  decide +kernel

def lpqOrder10Cert2655 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7407,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8)],
  demands := [(2, 4), (5, 6), (5, 9)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2655_valid : lpqSparseCertificateCheck lpqOrder10Cert2655 = true := by
  decide +kernel

def lpqOrder10Cert2656 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7408,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8)],
  demands := [(5, 6), (5, 9)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2656_valid : lpqSparseCertificateCheck lpqOrder10Cert2656 = true := by
  decide +kernel

def lpqOrder10Cert2657 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7420,
  edges := [(0, 5), (0, 9), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9)],
  demands := [(0, 3), (3, 4), (5, 6), (5, 7), (5, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2657_valid : lpqSparseCertificateCheck lpqOrder10Cert2657 = true := by
  decide +kernel

def lpqOrder10Cert2658 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7422,
  edges := [(0, 5), (0, 9), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9)],
  demands := [(5, 6), (5, 7), (5, 8)],
  weights := [25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2658_valid : lpqSparseCertificateCheck lpqOrder10Cert2658 = true := by
  decide +kernel

def lpqOrder10Cert2659 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7430,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (4, 9)],
  demands := [(2, 4), (3, 4), (5, 6), (5, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ))), (16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2659_valid : lpqSparseCertificateCheck lpqOrder10Cert2659 = true := by
  decide +kernel

def lpqOrder10Cert2660 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7431,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9)],
  demands := [(3, 4), (5, 6), (5, 7)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2660_valid : lpqSparseCertificateCheck lpqOrder10Cert2660 = true := by
  decide +kernel

def lpqOrder10Cert2661 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7432,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9)],
  demands := [(0, 1), (1, 4), (5, 6), (5, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(97, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2661_valid : lpqSparseCertificateCheck lpqOrder10Cert2661 = true := by
  decide +kernel

def lpqOrder10Cert2662 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7433,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9)],
  demands := [(0, 1), (0, 4), (5, 6), (5, 7), (5, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2662_valid : lpqSparseCertificateCheck lpqOrder10Cert2662 = true := by
  decide +kernel

def lpqOrder10Cert2663 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7434,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9)],
  demands := [(5, 6), (5, 7)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2663_valid : lpqSparseCertificateCheck lpqOrder10Cert2663 = true := by
  decide +kernel

end Erdos23
