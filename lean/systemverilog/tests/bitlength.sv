// Examples from IEEE 1800-2023 11.6.2, 11.6.3, 11.7
module bitlength();
  logic [3:0] a, b, c;
  logic [4:0] d;
  logic [15:0] answer, sumA;
  logic [16:0] sumB;
  logic [7:0] regA, regB;
  logic signed [7:0] regS;
  initial begin
    sumA = a + b;               // evaluates using 16 bits
    sumB = a + b;               // evaluates using 17 bits
    answer = (a + b + 0) >> 1;  // 32 bits, due to the unsized 0
    $display("answer = %b", c ? (a&b) : d);  // a&b has length 5
    answer = {a**b};            // a**b is self-determined: 4 bits
    answer = a**b;              // 16 bits
    regA = $unsigned(-4);
    regS = $signed(4'b1100);
    regS = regA + regB;         // unsigned addition
    regS = byte'(regA) + byte'(regB);   // signed addition
    regS = signed'(regA) + signed'(regB);
  end
endmodule
