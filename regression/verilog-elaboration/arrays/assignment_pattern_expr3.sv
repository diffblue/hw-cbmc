module main;

  // 1800-2017 A.6.7.1: the type of an assignment pattern expression
  // may be given by a ps_parameter_identifier, which must denote a type
  parameter T = 3;

  bit [1:0] x;
  bit z, b;

  initial x = T'{z, b};

endmodule
