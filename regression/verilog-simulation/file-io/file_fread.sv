// $fread (1800-2017 21.3.4.4)
module main;
  int fd, r;
  logic [31:0] w;
  logic [11:0] n;
  logic [7:0] m [3:0];
  logic [15:0] u [10:13];
  byte two [0:1][0:2];
  string s;

  initial begin
    fd = $fopen("data_file_fread.out", "w+");
    for(int i = 1; i <= 30; i++) $fwrite(fd, "%c", i);
    r = $rewind(fd);
    r = $fread(w, fd);
    $display("%0d %h", r, w);
    // the most significant bits of the bytes are not used
    r = $fread(n, fd);
    $display("%0d %h", r, n);
    // from the lowest address
    r = $fread(m, fd);
    $display("%0d %h %h %h %h", r, m[0], m[1], m[2], m[3]);
    r = $fread(u, fd, 11, 2);
    $display("%0d %h %h %h %h", r, u[10], u[11], u[12], u[13]);
    r = $fread(m, fd, 3);
    $display("%0d %h %h %h %h", r, m[0], m[1], m[2], m[3]);
    r = $fread(two, fd);
    $display("%0d %h %h %h %h", r, two[0][0], two[0][2], two[1][0], two[1][2]);
    r = $fread(u, fd);
    $display("%0d %h %h %h %h", r, u[10], u[11], u[12], u[13]);
    // the file has one more byte
    r = $fread(w, fd);
    $display("%0d %h", r, w);
    r = $fread(w, fd);
    $display("%0d %h", r, w);
    $fclose(fd);
  end
endmodule
