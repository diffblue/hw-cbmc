// Only the selected generate blocks are elaborated (27.5): the blocks for
// other targets instantiate modules that do not exist.  Zero replications
// inside concatenations have size zero (11.4.12.1).
module pad #(parameter int W = 4, parameter string TARGET = "SIM")
  (input logic [W-1:0] a, output logic [7:0] y);
  if (TARGET == "FPGA") begin : g_fpga
    IBUF ib [W-1:0] (.I(a), .O(y[W-1:0]));
  end else begin : g_sim
    assign y = {{(8-W){1'b1}}, a};
  end
endmodule

module top;
  logic [7:0] a = 8'h5a;
  logic [7:0] y4, y8;
  pad #(.W(4)) p4 (.a(a[3:0]), .y(y4));
  pad #(.W(8)) p8 (.a(a), .y(y8));
  localparam logic [3:0] C = {2'b10, {0{1'b1}}, 2'b01};
  wire [3:0] r = {2{{0{a}}, a[1:0]}};
  initial begin
    #1;
    $display("y4=%h y8=%h C=%b r=%b", y4, y8, C, r);
    $display("%b", {{0{a}}, 3'b101, {(8-8){1'b0}}});
  end
endmodule
