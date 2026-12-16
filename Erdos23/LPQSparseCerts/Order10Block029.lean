module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert0696 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2074,
  edges := [(0, 6), (0, 7), (1, 7), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(0, 3), (0, 4), (0, 5), (6, 8), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0696_valid : lpqSparseCertificateCheck lpqOrder10Cert0696 = true := by
  decide +kernel

def lpqOrder10Cert0697 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2075,
  edges := [(0, 6), (0, 7), (0, 9), (1, 7), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(6, 8)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0697_valid : lpqSparseCertificateCheck lpqOrder10Cert0697 = true := by
  decide +kernel

def lpqOrder10Cert0698 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2076,
  edges := [(0, 6), (0, 7), (1, 7), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(0, 3), (0, 4), (0, 5), (6, 8), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0698_valid : lpqSparseCertificateCheck lpqOrder10Cert0698 = true := by
  decide +kernel

def lpqOrder10Cert0699 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2077,
  edges := [(0, 6), (0, 7), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(6, 8)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0699_valid : lpqSparseCertificateCheck lpqOrder10Cert0699 = true := by
  decide +kernel

def lpqOrder10Cert0700 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2087,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(2, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0700_valid : lpqSparseCertificateCheck lpqOrder10Cert0700 = true := by
  decide +kernel

def lpqOrder10Cert0701 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2088,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(2, 3), (2, 4), (2, 5)],
  weights := [25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0701_valid : lpqSparseCertificateCheck lpqOrder10Cert0701 = true := by
  decide +kernel

def lpqOrder10Cert0702 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2089,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0702_valid : lpqSparseCertificateCheck lpqOrder10Cert0702 = true := by
  decide +kernel

def lpqOrder10Cert0703 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2090,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(6, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0703_valid : lpqSparseCertificateCheck lpqOrder10Cert0703 = true := by
  decide +kernel

def lpqOrder10Cert0704 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2091,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0704_valid : lpqSparseCertificateCheck lpqOrder10Cert0704 = true := by
  decide +kernel

def lpqOrder10Cert0705 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2097,
  edges := [(0, 6), (0, 7), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(0, 3), (0, 4), (0, 5), (6, 8), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0705_valid : lpqSparseCertificateCheck lpqOrder10Cert0705 = true := by
  decide +kernel

def lpqOrder10Cert0706 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2098,
  edges := [(0, 6), (0, 7), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(6, 8)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0706_valid : lpqSparseCertificateCheck lpqOrder10Cert0706 = true := by
  decide +kernel

def lpqOrder10Cert0707 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2101,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0707_valid : lpqSparseCertificateCheck lpqOrder10Cert0707 = true := by
  decide +kernel

def lpqOrder10Cert0708 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2152,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9)],
  demands := [(1, 9), (2, 9), (3, 9), (4, 7), (4, 8), (5, 7), (5, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0708_valid : lpqSparseCertificateCheck lpqOrder10Cert0708 = true := by
  decide +kernel

def lpqOrder10Cert0709 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2160,
  edges := [(0, 6), (0, 7), (1, 7), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9), (6, 8), (7, 9)],
  demands := [(1, 8), (2, 8), (5, 6)],
  weights := [25, 25, 25],
  dualCuts := [(412, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0709_valid : lpqSparseCertificateCheck lpqOrder10Cert0709 = true := by
  decide +kernel

def lpqOrder10Cert0710 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2162,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9), (8, 9)],
  demands := [(4, 7), (5, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0710_valid : lpqSparseCertificateCheck lpqOrder10Cert0710 = true := by
  decide +kernel

def lpqOrder10Cert0711 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2198,
  edges := [(0, 6), (0, 7), (1, 7), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9)],
  demands := [(1, 8), (1, 9), (2, 8), (2, 9), (3, 7), (4, 7), (5, 7)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(67, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0711_valid : lpqSparseCertificateCheck lpqOrder10Cert0711 = true := by
  decide +kernel

def lpqOrder10Cert0712 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2201,
  edges := [(0, 6), (0, 7), (1, 7), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9), (7, 9)],
  demands := [(1, 8), (2, 8)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0712_valid : lpqSparseCertificateCheck lpqOrder10Cert0712 = true := by
  decide +kernel

def lpqOrder10Cert0713 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2214,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9), (8, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0713_valid : lpqSparseCertificateCheck lpqOrder10Cert0713 = true := by
  decide +kernel

def lpqOrder10Cert0714 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2227,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (4, 8), (5, 9)],
  demands := [(0, 5), (2, 3), (2, 4), (3, 5), (4, 5), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(274, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0714_valid : lpqSparseCertificateCheck lpqOrder10Cert0714 = true := by
  decide +kernel

def lpqOrder10Cert0715 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2228,
  edges := [(0, 6), (0, 7), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (4, 8), (5, 9)],
  demands := [(0, 3), (0, 4), (0, 5), (3, 5), (4, 5), (6, 8), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (2 : ℚ))), (463, ((25 : ℚ) / (2 : ℚ))), (479, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0715_valid : lpqSparseCertificateCheck lpqOrder10Cert0715 = true := by
  decide +kernel

def lpqOrder10Cert0716 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2229,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (4, 8), (5, 9)],
  demands := [(0, 5), (3, 5), (4, 5), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0716_valid : lpqSparseCertificateCheck lpqOrder10Cert0716 = true := by
  decide +kernel

def lpqOrder10Cert0717 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2230,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (5, 8)],
  demands := [(1, 4), (1, 5), (2, 4), (2, 5), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(323, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0717_valid : lpqSparseCertificateCheck lpqOrder10Cert0717 = true := by
  decide +kernel

def lpqOrder10Cert0718 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2231,
  edges := [(0, 6), (0, 7), (1, 7), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (5, 8)],
  demands := [(0, 3), (0, 4), (0, 5), (2, 4), (2, 5), (6, 8), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(413, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0718_valid : lpqSparseCertificateCheck lpqOrder10Cert0718 = true := by
  decide +kernel

def lpqOrder10Cert0719 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2232,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (5, 8)],
  demands := [(2, 4), (2, 5), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ))), (2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0719_valid : lpqSparseCertificateCheck lpqOrder10Cert0719 = true := by
  decide +kernel

end Erdos23
