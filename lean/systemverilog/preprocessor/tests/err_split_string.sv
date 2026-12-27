// illegal: macro text split across a string literal (22.5.1)
`define first_half "start of string
$display(`first_half end of string");
