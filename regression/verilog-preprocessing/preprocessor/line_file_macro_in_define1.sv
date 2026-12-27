// `__LINE__ and `__FILE__ in the text of a macro (1800-2017 22.13)
`define L `__LINE__
`define F `__FILE__
module main;
  initial $display("%0d", `L);
  initial $display("%s", `F);
endmodule
