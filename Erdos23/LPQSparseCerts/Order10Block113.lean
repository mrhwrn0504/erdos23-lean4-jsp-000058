module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert2712 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7559,
  edges := [(0, 5), (0, 6), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9)],
  demands := [(0, 3), (1, 3), (3, 4), (5, 7), (5, 8), (6, 7)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(68, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2712_valid : lpqSparseCertificateCheck lpqOrder10Cert2712 = true := by
  decide +kernel

def lpqOrder10Cert2713 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7560,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9)],
  demands := [(0, 1), (0, 4), (1, 4), (5, 6), (5, 7), (5, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2713_valid : lpqSparseCertificateCheck lpqOrder10Cert2713 = true := by
  decide +kernel

def lpqOrder10Cert2714 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7562,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9)],
  demands := [(0, 4), (1, 4), (5, 6), (5, 7), (5, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(24, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2714_valid : lpqSparseCertificateCheck lpqOrder10Cert2714 = true := by
  decide +kernel

def lpqOrder10Cert2715 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7564,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 3), (5, 6), (5, 7), (5, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2715_valid : lpqSparseCertificateCheck lpqOrder10Cert2715 = true := by
  decide +kernel

def lpqOrder10Cert2716 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7565,
  edges := [(0, 5), (0, 9), (1, 6), (1, 7), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 1), (1, 4), (5, 6), (5, 7), (5, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2716_valid : lpqSparseCertificateCheck lpqOrder10Cert2716 = true := by
  decide +kernel

def lpqOrder10Cert2717 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7567,
  edges := [(0, 5), (0, 9), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 6), (5, 7), (5, 8)],
  weights := [25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2717_valid : lpqSparseCertificateCheck lpqOrder10Cert2717 = true := by
  decide +kernel

def lpqOrder10Cert2718 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7571,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (2, 7), (2, 8), (3, 7), (3, 9), (4, 7), (5, 8), (5, 9)],
  demands := [(0, 4), (1, 2), (1, 3), (1, 4), (1, 5), (4, 5), (6, 7)],
  weights := [25, 25, 25, 49, 25, 25, 25],
  dualCuts := [(8, ((49 : ℚ) / (2 : ℚ))), (33, ((49 : ℚ) / (2 : ℚ))), (41, ((1 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2718_valid : lpqSparseCertificateCheck lpqOrder10Cert2718 = true := by
  decide +kernel

def lpqOrder10Cert2719 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7574,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 1), (1, 4), (5, 6), (5, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(97, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2719_valid : lpqSparseCertificateCheck lpqOrder10Cert2719 = true := by
  decide +kernel

def lpqOrder10Cert2720 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7575,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 6), (5, 7)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2720_valid : lpqSparseCertificateCheck lpqOrder10Cert2720 = true := by
  decide +kernel

def lpqOrder10Cert2721 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7578,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 1), (5, 6), (5, 7), (5, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2721_valid : lpqSparseCertificateCheck lpqOrder10Cert2721 = true := by
  decide +kernel

def lpqOrder10Cert2722 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7579,
  edges := [(0, 5), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 6), (5, 7), (5, 8)],
  weights := [25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2722_valid : lpqSparseCertificateCheck lpqOrder10Cert2722 = true := by
  decide +kernel

def lpqOrder10Cert2723 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7581,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 6), (5, 7)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2723_valid : lpqSparseCertificateCheck lpqOrder10Cert2723 = true := by
  decide +kernel

def lpqOrder10Cert2724 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7610,
  edges := [(0, 5), (0, 6), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9)],
  demands := [(0, 3), (5, 7), (5, 8), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(462, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2724_valid : lpqSparseCertificateCheck lpqOrder10Cert2724 = true := by
  decide +kernel

def lpqOrder10Cert2725 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7618,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (4, 8), (5, 9)],
  demands := [(0, 4), (1, 3), (2, 5), (3, 4), (3, 5), (4, 5)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (2 : ℚ))), (8, ((25 : ℚ) / (2 : ℚ))), (206, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (2 : ℚ)))],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert2725_valid : lpqSparseCertificateCheck lpqOrder10Cert2725 = true := by
  decide +kernel

def lpqOrder10Cert2726 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7623,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (3, 8), (3, 9), (4, 8), (5, 9)],
  demands := [(1, 5), (2, 3), (2, 4), (2, 5), (4, 5)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ))), (16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2726_valid : lpqSparseCertificateCheck lpqOrder10Cert2726 = true := by
  decide +kernel

def lpqOrder10Cert2727 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7625,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9)],
  demands := [(1, 2), (1, 3), (1, 4), (5, 7), (6, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2727_valid : lpqSparseCertificateCheck lpqOrder10Cert2727 = true := by
  decide +kernel

def lpqOrder10Cert2728 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7626,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9)],
  demands := [(0, 3), (1, 3), (3, 4), (5, 7), (6, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(68, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2728_valid : lpqSparseCertificateCheck lpqOrder10Cert2728 = true := by
  decide +kernel

def lpqOrder10Cert2729 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7627,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9)],
  demands := [(1, 4), (3, 4), (5, 7), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(72, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2729_valid : lpqSparseCertificateCheck lpqOrder10Cert2729 = true := by
  decide +kernel

def lpqOrder10Cert2730 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7628,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9)],
  demands := [(1, 3), (5, 7), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(70, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2730_valid : lpqSparseCertificateCheck lpqOrder10Cert2730 = true := by
  decide +kernel

def lpqOrder10Cert2731 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7629,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9)],
  demands := [(5, 7), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2731_valid : lpqSparseCertificateCheck lpqOrder10Cert2731 = true := by
  decide +kernel

def lpqOrder10Cert2732 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7655,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (3, 7), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9)],
  demands := [(4, 8)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2732_valid : lpqSparseCertificateCheck lpqOrder10Cert2732 = true := by
  decide +kernel

def lpqOrder10Cert2733 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7659,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (5, 9)],
  demands := [(2, 3), (2, 4), (2, 5), (4, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2733_valid : lpqSparseCertificateCheck lpqOrder10Cert2733 = true := by
  decide +kernel

def lpqOrder10Cert2734 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7661,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (3, 7), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9), (8, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2734_valid : lpqSparseCertificateCheck lpqOrder10Cert2734 = true := by
  decide +kernel

def lpqOrder10Cert2735 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7663,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9)],
  demands := [(3, 4), (5, 6), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2735_valid : lpqSparseCertificateCheck lpqOrder10Cert2735 = true := by
  decide +kernel

end Erdos23
