// An interface instance with modports (25.5) and a function (25.7); the
// signals are accessed through ports with modports, through a generic
// interface port passed down two levels, and through the instance name.
interface bus_if (input logic clk);
  logic [3:0] data;
  logic valid;
  logic ready;
  modport src (output data, valid, input ready, input clk);
  modport dst (input data, valid, output ready, input clk);
  function automatic logic [3:0] inc(logic [3:0] x);
    return x + 1'b1;
  endfunction
endinterface

module producer (bus_if.src b, input logic [3:0] d);
  always_ff @(posedge b.clk) begin
    b.data <= d;
    b.valid <= b.ready;
  end
endmodule

module consumer (bus_if.dst b, output logic [3:0] q);
  assign b.ready = 1'b1;
  always_ff @(posedge b.clk) if (b.valid) q <= b.data;
endmodule

// a generic interface port, passed on
module mid (interface b, output logic [3:0] q);
  consumer c(.b(b), .q(q));
endmodule

module top (input logic clk, input logic [3:0] d, output logic [3:0] q, n);
  bus_if bi(.clk(clk));
  producer p(.b(bi.src), .d(d));
  mid m(.b(bi), .q(q));
  assign n = bi.inc(bi.data);
endmodule
