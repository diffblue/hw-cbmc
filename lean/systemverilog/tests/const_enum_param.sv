// An enum-typed parameter passed down through instances (23.10): the
// override is a value of the enum type (6.19.3).
package acc_pkg;
  typedef enum logic [2:0] { RO, RW, WO, RC } acc_e;
endpackage

module const_enum_leaf import acc_pkg::*; #(parameter acc_e Acc = RW) (output logic [7:0] o);
  // RC is 3, so o has 4 bits more than for RW
  localparam int W = (Acc == RC) ? 8 : 4;
  logic [W-1:0] v;
  assign o = 8'($bits(v));
endmodule

module const_enum_mid import acc_pkg::*; #(parameter acc_e Acc = RO) (output logic [7:0] o);
  const_enum_leaf #(.Acc(Acc)) u(.o);
endmodule

module const_enum_param import acc_pkg::*;;
  logic [7:0] o1, o2;
  const_enum_mid #(.Acc(RC)) m1(.o(o1));
  const_enum_mid m2(.o(o2));
  logic [$bits(m1.u.v)-1:0] a;
  logic [$bits(m2.u.v)-1:0] b;
  // a negative unpacked size is an error
  bit c1 [($bits(a) == 8 && $bits(b) == 4) ? 1 : -1];
endmodule
