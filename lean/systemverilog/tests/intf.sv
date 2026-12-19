// Interfaces and modports (Clause 25)
interface bus_if #(parameter W = 8) (input logic clk);
  logic [W-1:0] data;
  logic valid, ready;
  modport source (output data, valid, input ready, clk);
  modport sink (input data, valid, clk, output ready);
endinterface

module producer(bus_if.source b);
  always_ff @(posedge b.clk) begin
    b.valid <= 1'b1;
    b.data <= b.data + 1;
  end
endmodule

module consumer(bus_if.sink b, output logic [7:0] last);
  assign b.ready = 1'b1;
  always_ff @(posedge b.clk)
    if (b.valid) last <= b.data;
endmodule

module top(input logic clk, output logic [7:0] q);
  bus_if #(.W(8)) bus (clk);
  producer p (.b(bus.source));
  consumer c (.b(bus), .last(q));
endmodule
