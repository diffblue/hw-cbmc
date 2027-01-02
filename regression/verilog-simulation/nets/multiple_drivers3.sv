// Nets driven by the output and inout ports of several instances.
module driver(input en, input d, output q);
  assign q = en ? d : 1'bz;
endmodule

module var_driver(input d, output reg q);
  initial begin
    q = 0;
    #15 q = 1;
  end
endmodule

module part(output [3:0] q, input d);
  assign q[1] = d;
endmodule

module transceiver(inout [1:0] io, input en, input [1:0] d, output [1:0] r);
  assign io = en ? d : 2'bzz;
  assign r = io;
endmodule

module wrapper(inout [1:0] io, input en, input [1:0] d, output [1:0] r);
  transceiver t(.io(io), .en(en), .d(d), .r(r));
endmodule

module main;
  reg e0, e1, d0, d1;
  wire w;
  tri1 p;
  driver u0(e0, d0, w);
  driver u1(.q(w), .en(e1), .d(d1));
  driver u2(e0, d0, p);
  driver u3(e1, d1, p);

  wire v;
  var_driver v0(d0, v);
  assign v = d1;

  tri0 [3:0] k;
  part k0(k, d0);
  assign k[3:2] = {d1, d1};

  wire [3:0] io;
  wire [1:0] r0, r1;
  transceiver x0(io[2:1], e0, {d0, 1'b1}, r0);
  wrapper x1(.io({io[1], io[2]}), .en(e1), .d({d1, 1'b1}), .r(r1));

  integer i;
  initial begin
    for(i = 0; i < 16; i = i + 1) begin
      {e0, e1, d0, d1} = i;
      #2 $display("%b%b%b%b w=%b p=%b v=%b k=%b io=%b r0=%b r1=%b",
        e0, e1, d0, d1, w, p, v, k, io, r0, r1);
    end
  end
endmodule
