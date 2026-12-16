module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert3720 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10762,
  edges := [(0, 5), (0, 6), (0, 7), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(5, 8), (5, 9)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3720_valid : lpqSparseCertificateCheck lpqOrder10Cert3720 = true := by
  decide +kernel

def lpqOrder10Cert3721 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10763,
  edges := [(0, 5), (0, 6), (0, 7), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3721_valid : lpqSparseCertificateCheck lpqOrder10Cert3721 = true := by
  decide +kernel

def lpqOrder10Cert3722 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10764,
  edges := [(0, 5), (0, 6), (0, 7), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3722_valid : lpqSparseCertificateCheck lpqOrder10Cert3722 = true := by
  decide +kernel

def lpqOrder10Cert3723 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10765,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 9), (3, 6), (3, 8), (3, 9), (4, 6), (4, 8), (4, 9)],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3723_valid : lpqSparseCertificateCheck lpqOrder10Cert3723 = true := by
  decide +kernel

def lpqOrder10Cert3724 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10766,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 5), (1, 6), (1, 7), (1, 8), (2, 5), (2, 7), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3724_valid : lpqSparseCertificateCheck lpqOrder10Cert3724 = true := by
  decide +kernel

def lpqOrder10Cert3725 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10769,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 6), (3, 8), (3, 9), (4, 7), (4, 9), (5, 9)],
  demands := [(1, 5), (2, 5)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3725_valid : lpqSparseCertificateCheck lpqOrder10Cert3725 = true := by
  decide +kernel

def lpqOrder10Cert3726 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10771,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3726_valid : lpqSparseCertificateCheck lpqOrder10Cert3726 = true := by
  decide +kernel

def lpqOrder10Cert3727 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10772,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 5), (1, 6), (1, 8), (1, 9), (2, 5), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3727_valid : lpqSparseCertificateCheck lpqOrder10Cert3727 = true := by
  decide +kernel

def lpqOrder10Cert3728 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10773,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(5, 6), (5, 9)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3728_valid : lpqSparseCertificateCheck lpqOrder10Cert3728 = true := by
  decide +kernel

def lpqOrder10Cert3729 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10774,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3729_valid : lpqSparseCertificateCheck lpqOrder10Cert3729 = true := by
  decide +kernel

def lpqOrder10Cert3730 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10775,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3730_valid : lpqSparseCertificateCheck lpqOrder10Cert3730 = true := by
  decide +kernel

def lpqOrder10Cert3731 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10776,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 5), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 6), (3, 7), (3, 9), (4, 6), (4, 8), (4, 9)],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3731_valid : lpqSparseCertificateCheck lpqOrder10Cert3731 = true := by
  decide +kernel

def lpqOrder10Cert3732 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10777,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 5), (1, 6), (1, 8), (1, 9), (2, 5), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3732_valid : lpqSparseCertificateCheck lpqOrder10Cert3732 = true := by
  decide +kernel

def lpqOrder10Cert3733 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10779,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (5, 9)],
  demands := [(1, 5), (4, 5)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3733_valid : lpqSparseCertificateCheck lpqOrder10Cert3733 = true := by
  decide +kernel

def lpqOrder10Cert3734 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10780,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 6), (3, 7), (3, 9), (4, 6), (4, 8), (4, 9)],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3734_valid : lpqSparseCertificateCheck lpqOrder10Cert3734 = true := by
  decide +kernel

def lpqOrder10Cert3735 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10781,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3735_valid : lpqSparseCertificateCheck lpqOrder10Cert3735 = true := by
  decide +kernel

def lpqOrder10Cert3736 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10782,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 6), (3, 7), (3, 9), (4, 6), (4, 8), (4, 9)],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3736_valid : lpqSparseCertificateCheck lpqOrder10Cert3736 = true := by
  decide +kernel

def lpqOrder10Cert3737 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10783,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 5), (1, 6), (1, 8), (1, 9), (2, 5), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3737_valid : lpqSparseCertificateCheck lpqOrder10Cert3737 = true := by
  decide +kernel

def lpqOrder10Cert3738 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10785,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3738_valid : lpqSparseCertificateCheck lpqOrder10Cert3738 = true := by
  decide +kernel

def lpqOrder10Cert3739 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10786,
  edges := [(0, 5), (0, 6), (0, 7), (1, 5), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3739_valid : lpqSparseCertificateCheck lpqOrder10Cert3739 = true := by
  decide +kernel

def lpqOrder10Cert3740 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10787,
  edges := [(0, 4), (0, 5), (0, 7), (1, 4), (1, 5), (1, 8), (2, 6), (2, 7), (2, 8), (3, 6), (3, 7), (3, 8), (4, 9), (5, 9), (6, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3740_valid : lpqSparseCertificateCheck lpqOrder10Cert3740 = true := by
  decide +kernel

def lpqOrder10Cert3741 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10788,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 7), (1, 8), (1, 9), (2, 5), (2, 7), (2, 9), (3, 6), (3, 7), (3, 8), (4, 6), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3741_valid : lpqSparseCertificateCheck lpqOrder10Cert3741 = true := by
  decide +kernel

def lpqOrder10Cert3742 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10789,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 5), (1, 6), (1, 7), (1, 8), (2, 5), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3742_valid : lpqSparseCertificateCheck lpqOrder10Cert3742 = true := by
  decide +kernel

def lpqOrder10Cert3743 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10790,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 6), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3743_valid : lpqSparseCertificateCheck lpqOrder10Cert3743 = true := by
  decide +kernel

end Erdos23
