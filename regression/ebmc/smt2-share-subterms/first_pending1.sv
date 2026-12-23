// A loop that ends in break: clear the lowest pending request.
// The value of first after iteration k repeats iterations 0 to k-1.
module main(input clk, input [7:0] req);
  reg [7:0] pending;
  logic [3:0] first;

  initial pending = 0;

  always_comb begin
    first = 8;
    for(integer k = 0; k < 8; k++)
      if(pending[k]) begin
        first = k;
        break;
      end
  end

  always_ff @(posedge clk) begin
    pending <= pending | req;
    if(first != 8)
      pending[first] <= 0;
  end

  p0: assert property (@(posedge clk) first <= 8);
  p1: assert property (@(posedge clk) pending != 8'hff);
endmodule
