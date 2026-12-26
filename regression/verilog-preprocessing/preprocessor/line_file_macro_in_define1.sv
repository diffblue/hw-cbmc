// `__LINE__ and `__FILE__ in the text of a macro (1800-2017 22.13)
`define L `__LINE__
`define F `__FILE__
module main;
  p0: assert final (`L == 5);
  p1: assert final (`F == "line_file_macro_in_define1.sv");
endmodule
