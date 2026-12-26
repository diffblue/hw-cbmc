module main(input [1:0] request, input c, output reg [1:0] grant, output z);
  reg granted;
  always @(*) begin
    grant = 0;
    granted = 0;
    if(request[0]) begin
      grant[0] = 1;
      granted = 1;
    end
    // the condition converts the bit granted to bool
    if(!granted && request[1])
      grant[1] = 1;
  end
  assign z = |c;
endmodule
