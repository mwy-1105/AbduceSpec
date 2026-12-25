// from x509-parser
// https://github.com/ANSSI-FR/x509-parser/blob/6f3bae3c52989180df6af46da1acb0329315b82a/src/x509-common.c#L2235-L2273

#include <stdint.h>
#include <unistd.h>

typedef uint8_t	  u8;
typedef uint16_t u16;
typedef uint32_t u32;
typedef uint64_t u64;

#define X509_FILE_NUM 1 /* See x509-utils.h for rationale */

/*
 * Historically, we used -__LINE__ as return value. This worked well when
 * the parser was a single file. Now that we have multiple files in the
 * project, we encode a unique numerical identifier for each file in the
 * return value. For that to work, we need each *implementation* file
 * to define a unique value for X509_FILE_NUM at its beginning.
 */
#define X509_FILE_LINE_NUM_ERR -1

int check_ia5_string(const u8 *buf, u32 len)
{
	u32 i;

	if ((buf == NULL) || (len == 0)) {
		return -X509_FILE_LINE_NUM_ERR;
		//ERROR_TRACE_APPEND(X509_FILE_LINE_NUM_ERR);
	}

	for (i = 0; i < len; i++) {
		if (buf[i] > 0x7f) {
			return -X509_FILE_LINE_NUM_ERR;
			//ERROR_TRACE_APPEND(X509_FILE_LINE_NUM_ERR);
		}
	}

	return 0;
}



int main() {
	u8 buf[5];
	u32 len = 5;

	int ret = check_ia5_string(&buf[0], len);
	//@ assert ret == 0 ==> \forall integer i; 0 <= i < len ==> (buf[i] <= 0x7f);

	return ret;
}