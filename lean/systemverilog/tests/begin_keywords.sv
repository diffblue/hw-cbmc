// `begin_keywords changes the reserved keywords for a region (22.14).
`begin_keywords "1364-2001"
module old_style;
  reg int, string;
  always @(int) string = int;
endmodule
`end_keywords
module new_style;
  int i;
  string s;
endmodule
