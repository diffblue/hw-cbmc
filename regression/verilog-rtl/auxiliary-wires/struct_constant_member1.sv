module main(input [7:0] a, b, output reg [7:0] y);

  typedef struct {
    int length;
    logic [7:0] data;
  } packet_t;

  packet_t packet;

  always_comb begin
    // a constant, and a large value
    packet = '{length: 4,
               data: (a + b) * (a - b) + (a ^ b) * (a | b) +
                     (a & b) * (a + 1) + (b + 2) * (a + 3) +
                     (b + 4) * (a + 5) + (b + 6) * (a + 7) +
                     (b + 8) * (a + 9) + (b + 10) * (a + 11)};

    y = packet.data;

    // the loop bound is a member of the struct
    for(int i = 0; i < packet.length; i++)
      y = y + a;
  end

  p0: assert final (y == 8'(packet.data + 4 * a));

endmodule
