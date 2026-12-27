module top;
  reg [7:0] x;
  reg [39:0] w;
  reg signed [7:0] s;
  initial begin
    // unbased unsized literals have the width of the context
    x = '1;
    $display(":%h:", x);
    x = '0;
    $display(":%h:", x);
    w = '1;
    $display(":%h:", w);
    x = 8'h5a ^ '1;
    $display(":%h:", x);

    // based unsized literals
    x = 'h1f;
    $display(":%h:", x);
    x = 'b101;
    $display(":%h:", x);
    x = 'o17;
    $display(":%h:", x);
    x = 'd10 + 1;
    $display(":%h:", x);
    w = 'hff_ffff_ffff;
    $display(":%h:", w);

    // signed
    s = -'sd3;
    $display(":%d:", s);

    // in a condition
    x = 8'h0f;
    if(x == 'hf)
      $display("equal");
    if(x != '1)
      $display("not all ones");
  end
endmodule
