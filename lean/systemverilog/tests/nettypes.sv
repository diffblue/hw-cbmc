// User-defined nettypes (6.6.7, 6.7.2) and generic interconnect (6.6.8)
package NetsPkg;
  nettype real realNet;
endpackage : NetsPkg

typedef struct {
  real field1;
  bit field2;
} T;

function automatic T Tsum (input T driver[]);
  Tsum.field1 = 0.0;
  foreach (driver[i])
    Tsum.field1 += driver[i].field1;
endfunction

nettype T wT;
nettype T wTsum with Tsum;
typedef real TR[5];
nettype TR wTR;
nettype wTsum nettypeid2;

class Base #(parameter p = 1);
  typedef struct {
    real r;
    bit [p-1:0] data;
  } T;
  static function T Tsum (input T driver[]);
    Tsum.r = 0.0;
    Tsum.data = 0;
    foreach (driver[i])
      Tsum.data += driver[i].data;
    Tsum.r = $itor(Tsum.data);
  endfunction
endclass

typedef Base#(32) MyBaseT;
nettype MyBaseT::T narrowTsum with MyBaseT::Tsum;
typedef Base#(64) MyBaseType;
nettype MyBaseType::T wideTsum with MyBaseType::Tsum;

module nets;
  narrowTsum net1;
  wideTsum net2;
  wT w1;
  wT w2[8];
  wTsum w3;
  wTsum w4[8];
  wTR w5;
  wTR w6[8];
  nettypeid2 w7;
  nettype logic [7:0] byteNet;
  nettype bit [3:0] nibbleNet;
  byteNet #2 b1 = 8'h5a;
  nibbleNet n1;
  NetsPkg::realNet r1;
  T tv;
  assign w1 = tv;
  assign w3 = tv;
  assign w3 = '{1.0, 1'b1};
  assign w2[0] = tv;
  assign w2[1] = tv;
  assign n1 = 4'h3;
  assign r1 = 2.5;
  initial $display("%f %h", r1, b1);
endmodule

module top();
  interconnect iBus[0:1];
  interconnect [3:0] w2;
  interconnect [3:0] w3 [1:0];
  interconnect #1 w4;
  lDriver l1(iBus[0]);
  rDriver r1(iBus[1]);
  rlMod m1(iBus);
  nibble n1(w2);
  nibble n2(.n(w3[0]));
  ports p(iBus[0], iBus[1]);
endmodule : top

module lDriver(output wire logic out);
endmodule : lDriver

module rDriver
  import NetsPkg::*;
  (output realNet out);
  assign out = 1.5;
endmodule : rDriver

module rlMod(input interconnect iBus[0:1]);
  lMod l1(iBus[0]);
  rMod r1(iBus[1]);
endmodule : rlMod

module lMod(input logic in);
endmodule

module rMod(input NetsPkg::realNet in);
endmodule

module nibble(inout [3:0] n);
endmodule

module ports(a, b);
  input interconnect a;
  input NetsPkg::realNet b;
endmodule
